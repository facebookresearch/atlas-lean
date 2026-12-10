# Equality in the radial bound for a nonnegative series

Let $F(z)=\sum_{n\ge 0}a_nz^n$ have nonnegative real coefficients and radius of convergence $\rho>0$. Suppose its support has at least two elements and period $d$, and write $r$ for the smallest support index. For $0<t<\rho$ and $u\in\mathbb C$ with $|u|=1$, the radial bound is $|F(tu)|\le F(t)$. Equality holds exactly when $u^d=1$, in which case $F(tu)=u^rF(t)$.



## Expansion

Prerequisites still to attach: [`norm_tsum_le_tsum_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/InfiniteSum.lean#L155) and [`Complex.re_eq_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Order.lean#L115).

## Depends on

- [Span and period of a coefficient support](support-span.md)

## Proof depends on

- [The period of a support is the gcd of its gaps](support-period-gcd.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.6.1, the support description after Definition IV.5, p. 266, and Lemma IV.1 and its proof, pp. 266–267](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [author errata, p. 267, line 1](https://ac.cs.princeton.edu/errata): use the difference of the same two support indices throughout the divisibility step.
