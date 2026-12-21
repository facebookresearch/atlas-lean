# Radius of convergence from consecutive coefficient ratios

Let $z_0\in\mathbb C$, and consider the complex power series $\sum_{n=0}^{\infty}a_n(z-z_0)^n$. Its radius of convergence $R\in[0,\infty]$ is the supremum of the radii $r\ge0$ for which the series of nonnegative terms $\sum_{n=0}^{\infty}|a_n|r^n$ converges. Suppose $a_n\ne0$ for all sufficiently large $n$, so the ordinary quotients $a_{n+1}/a_n$ are defined throughout a tail. If their moduli tend to $L\in[0,\infty]$, then

$$
R=\begin{cases}
  1/L & 0<L<\infty,\\
  \infty & L=0,\\
  0 & L=\infty.
\end{cases}
$$

Here $L=\infty$ means the moduli eventually exceed every finite bound. The formula determines the radius, not convergence at a point of its boundary.

## Depends on

- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): coefficient magnitudes.
- [Convergence to a real limit](../limits-of-real-sequences/limit.md): the limit of successive absolute coefficient ratios.
- [Convergence of a series in order](../convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md): the series of nonnegative real terms defining $R$ converges when its partial sums have a finite limit.
- [Least upper bound of a subset](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): take the supremum in the extended nonnegative reals, so an unbounded set of admissible radii gives infinite radius.

## Proof depends on

- [Tail of a geometric series](../convergence/limits-of-specific-sequences-and-partial-sums/has-sum-geometric-tail-of-norm-lt-one.md): in the convergent part of the ratio test, a geometric tail with ratio less than one majorizes the absolute terms.
- [Terms of a convergent series tend to zero](../convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): for fixed $r>0$, the ratio of successive terms $b_n=|a_n|r^n$ is eventually $r|a_{n+1}/a_n|$. If its limit is greater than one or is infinite, some $q>1$ satisfies $b_{n+1}\ge q b_n$ eventually; the positive tail cannot tend to zero.

## Sources

- Juan Carlos Ponce Campuzano, [*Complex Analysis: A Visual and Interactive Introduction*](https://complex-analysis.com/), English web edition, site version released in 2024, read 11 December 2026 (ISBN 978-0-6485736-0-9), chapter 5, [“Taylor Series,” subsection “For complex functions”](https://complex-analysis.com/content/taylor_series.html#section2), the three coefficient-ratio cases immediately before “Dynamic exploration.”
- Pinned Mathlib: [summable_of_ratio_test_tendsto_lt_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L838 "summable_of_ratio_test_tendsto_lt_one") gives convergence below one; [not_summable_of_ratio_norm_eventually_ge](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecificLimits/Normed.lean#L846 "not_summable_of_ratio_norm_eventually_ge") gives divergence from an eventual growth factor greater than one, also covering an infinite ratio limit.
- Pinned Mathlib: [FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto_ENNReal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/OfScalars.lean#L291 "FormalMultilinearSeries.ofScalars_radius_eq_inv_of_tendsto_ENNReal") is the stronger extended-quotient theorem.
