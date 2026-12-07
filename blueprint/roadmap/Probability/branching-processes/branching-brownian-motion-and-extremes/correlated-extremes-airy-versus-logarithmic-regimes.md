# Parabolic Airy$_2$ supremum identity for correlated KPZ extremes

In the determinantal and KPZ universality class of strongly correlated random systems, the global maximum of the stationary Airy$_2$ process minus a parabola has the exact GOE Tracy–Widom distribution $F_1(2^{2/3} s)$, contrasting with the randomly shifted Gumbel extremes of log-correlated fields.

Let $(\mathcal{A}_2(x))_{x \in \mathbb{R}}$ be the stationary Airy$_2$ process (so that $\mathcal{A}_2(x) - x^2$ is the time-$1$ KPZ fixed point started from narrow-wedge initial data, with one-point marginals $\mathbb{P}(\mathcal{A}_2(0) \le s) = F_2(s)$, the GUE Tracy–Widom distribution). Then the global supremum of the parabolic Airy$_2$ process is almost surely finite and has the exact GOE Tracy–Widom distribution $F_1$: for every $s \in \mathbb{R}$,

$$
\mathbb{P}\!\left(\sup_{x \in \mathbb{R}} \bigl(\mathcal{A}_2(x) - x^2\bigr) \le s\right) = F_1\bigl(2^{2/3} s\bigr).
$$

## Remarks

Together with the Bramson / Lalley–Sellke randomly shifted Gumbel law for branching Brownian motion and log-correlated Gaussian fields, this identity illustrates two major non-i.i.d. extreme-value universality classes for strongly correlated systems beyond the classical Gumbel, Fréchet, and Weibull regimes.

## Depends on

- [Universal logarithmic correction for log-correlated Gaussian fields](log-correlated-gaussian-fields-universal-extreme-shift.md)
- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [The KPZ fixed point from narrow-wedge data is the Airy$_2$ process](../../stochastic-processes/stochastic-heat-equation-and-kpz/airy2-process-from-narrow-wedge.md)

## Proof depends on

- [Airy kernel and the GUE Tracy–Widom distribution $F_2$](../../point-processes/determinantal-spectral-processes/airy-kernel-and-tracy-widom-f2-distribution.md)
- [The KPZ fixed point from narrow-wedge data is the Airy$_2$ process](../../stochastic-processes/stochastic-heat-equation-and-kpz/airy2-process-from-narrow-wedge.md)

## Expansion

Break into concrete theorems following Johansson (2003) and Corwin–Quastel–Remenik (2013):

1. Continuum Fredholm determinant formula for $\mathbb{P}(\mathcal{A}_2(x) \le g(x) \text{ for all } x \in [a, b])$ in terms of the Brownian scattering operator and the Airy kernel $K_{\mathrm{Ai}}$.
2. Exact kernel evaluation for the parabolic barrier $g(x) = s + x^2$ on $[-L, L]$ and passage to $L \to \infty$.
3. Algebraic identification of the limiting Fredholm determinant with the GOE Tracy–Widom distribution $F_1(2^{2/3} s)$.
4. Connection via point-to-line last-passage percolation / flat-initial TASEP to the KPZ fixed point variational formula.

## Sources

- K. Johansson, *Discrete polynuclear growth and determinantal processes*, Comm. Math. Phys. 242 (2003), 277–329, [Springer](https://doi.org/10.1007/s00220-003-0945-y).
- I. Corwin, J. Quastel, and D. Remenik, *Continuum statistics of the Airy$_2$ process*, Comm. Math. Phys. 317 (2013), 347–362, Theorem 1.1, [Springer](https://doi.org/10.1007/s00220-012-1582-0).
- S. N. Majumdar, A. Pal, and G. Schehr, *Extreme value statistics of correlated random variables: a pedagogical review*, Phys. Rep. 840 (2020), 1–32, [DOI](https://doi.org/10.1016/j.physrep.2019.10.005).
