# Degree bound for a finite sum of polynomials

Let $R$ be a semiring with identity, $I$ a finite subset of an index set $J$ and $(p_j)_{j\in J}$ a family in $R[X]$. With $\deg 0=-\infty$ and the empty maximum equal to $-\infty$,

$$
\deg\left(\sum_{j\in I}p_j\right)\le\max_{j\in I}\deg p_j.
$$

## Sources

- Mathlib, [`Polynomial.degree_sum_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Degree/Defs.lean#L387-L394), with [`Finset.sup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L41-L44) and [`Finset.sup_empty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Finset/Lattice/Fold.lean#L52-L54) for the maximum.
