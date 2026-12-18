# Aizenman-Duminil-Copin-Sidoravicius Continuity of Ising Magnetization at Tc

The spontaneous magnetization of the nearest-neighbour Ising ferromagnet on $\mathbb{Z}^d$, $d \ge 3$, vanishes at the critical temperature, so the transition is continuous and the critical Gibbs state is unique.

Let $d \ge 3$ and consider the Ising model on $\mathbb{Z}^d$ with energy $-\sum_{\langle x y \rangle} \sigma_x \sigma_y$ over nearest-neighbour pairs, zero field and inverse temperature $\beta \ge 0$. Let $m^\ast(\beta) = \langle \sigma_0 \rangle_\beta^{+}$ be the spontaneous magnetization, the infinite-volume limit of the expectation of $\sigma_0$ with plus boundary conditions, and let

$$
\beta_c = \inf \{ \beta \ge 0 : m^\ast(\beta) > 0 \} \in (0, \infty) .
$$

Then

$$
m^\ast(\beta_c) = 0 .
$$

Consequently $m^\ast$ is continuous at $\beta_c$, and the plus and minus states coincide at $\beta_c$, so the critical model has a unique Gibbs state.

## Context

The result settles that the three-dimensional Ising model, and with it the liquid-gas and binary-mixture critical points in its universality class, has a genuinely continuous transition without coexisting phases at criticality. The same argument applies to ferromagnetic pair interactions that are reflection positive in dimensions where the infrared bound holds.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof uses the random-current representation of Ising correlations and the switching lemma to show that a positive plus-state magnetization at $\beta$ forces non-vanishing long-range order in the free-boundary state, in the sense that spatial averages of $\langle \sigma_0 \sigma_x \rangle_\beta^{\mathrm{free}}$ over large boxes stay bounded below by $m^\ast(\beta)^2$. At $\beta_c$ the free state is the limit of the subcritical states from below, and the infrared bound from reflection positivity gives spatially averaged two-point functions decaying like $|x|^{-(d-2)}$, which tends to zero for $d \ge 3$; hence $m^\ast(\beta_c) = 0$. Continuity follows because $m^\ast$ vanishes below $\beta_c$ and is right-continuous, being an infimum of finite-volume plus-boundary magnetizations that are continuous and nondecreasing in $\beta$; uniqueness follows from the Lebowitz-Martin-Lof criterion. Prerequisites are the random-current representation and switching lemma, reflection positivity and the infrared bound, GKS and FKG inequalities, and the Lebowitz-Martin-Lof uniqueness criterion.

## Sources

- [M. Aizenman, H. Duminil-Copin and V. Sidoravicius, Random Currents and Continuity of Ising Model's Spontaneous Magnetization, Commun. Math. Phys. 334 (2015), 719-742](https://doi.org/10.1007/s00220-014-2093-y)
