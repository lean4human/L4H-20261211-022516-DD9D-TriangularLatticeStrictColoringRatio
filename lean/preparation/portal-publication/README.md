# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A strict improvement of the triangular lattice coloring ratio (Question 3, first part)

## Original statement

    Does there exist a positive integer $k$ such that $\frac{f(k)}{k}<\frac{1}{3}$?

## Source or original work

    Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble, Problems on the Triangular Lattice, arXiv:2405.12321v1 (20 May 2024), DOI 10.48550/arXiv.2405.12321. Section 2, page 8, first sentence of Question 3, following the discussion of the asymptotic upper bound. The definitions are on pages 1 and 2.

## Definitions and assumptions

    For each positive integer $n$, let $T_n$ be the triangular patch of the unit triangular lattice with $n$ rows in the Euclidean plane.
    
    $$T_n=\left\{\left(i+\frac{j}{2},\frac{\sqrt{3}\,j}{2}\right)\ \middle|\ i,j\in\mathbb{Z}_{\ge 0},\ i+j<n\right\}.$$
    
    A coloring with a palette of $m$ colors assigns one of those colors to each point, allowing unused colors. It is proper if every triple of pairwise distinct points forming an equilateral triangle uses at least two colors. All orientations and side lengths are included. Let $f(n)$ be the minimum palette size of a proper coloring of $T_n$. Equivalently, the question asks whether some positive integers $k,m$ with $3m<k$ admit a proper coloring of $T_k$ with a palette of $m$ colors.
