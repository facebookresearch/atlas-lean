# Aizenman-Higuchi Theorem on 2D Ising Gibbs States

Every infinite-volume Gibbs measure of the two-dimensional nearest-neighbour Ising ferromagnet at zero field is a convex combination of the plus and minus states, at every temperature; in particular no interface states exist in two dimensions.

Consider the Ising model on $\mathbb{Z}^2$ with energy $-J \sum_{\langle x y \rangle} \sigma_x \sigma_y$, $J > 0$, zero external field and inverse temperature $\beta \ge 0$. Let $\mathcal{G}_\beta$ be the set of Gibbs measures (probability measures on $\{-1, +1\}^{\mathbb{Z}^2}$ satisfying the DLR equations), and let $\mu_\beta^{+}$ and $\mu_\beta^{-}$ be the infinite-volume limits of the finite-volume Gibbs measures with plus and minus boundary conditions. Then

$$
\mathcal{G}_\beta = \{ \lambda \mu_\beta^{+} + (1 - \lambda) \mu_\beta^{-} : \lambda \in [0, 1] \} .
$$

Moreover $\mu_\beta^{+} \neq \mu_\beta^{-}$ if and only if $\beta J > K_c = \tfrac12 \log(1 + \sqrt{2})$, so the Gibbs state is unique for $\beta J \le K_c$, and for $\beta J > K_c$ the extremal Gibbs measures are exactly $\mu_\beta^{+}$ and $\mu_\beta^{-}$.

## Context

The theorem gives a complete description of phase coexistence in the planar Ising model and lattice gas: two pure phases and their mixtures, with no stable interfaces, because thermal fluctuations of a one-dimensional interface in the plane are unbounded. It contrasts sharply with Dobrushin's rigid interface states in three dimensions.

## Depends on

None.

## Proof depends on

- [Aizenman Translation Invariance of 2D Ising Gibbs States](aizenman-2d-ising-translation-invariance.md)
- [Yang Spontaneous Magnetization of the 2D Ising Model](yang-ising-spontaneous-magnetization.md)

## Expansion

By the translation-invariance theorem for planar Ising Gibbs states, every element of $\mathcal{G}_\beta$ is translation invariant. The remaining step is the classification of translation-invariant Gibbs states: by Lebowitz's argument, at every $\beta$ where the infinite-volume pressure is differentiable in $\beta$, every translation-invariant Gibbs state is a convex combination of $\mu_\beta^{\pm}$, and Onsager's exact free energy is differentiable at every $\beta$ for the square lattice. Finally $\mu_\beta^{+} = \mu_\beta^{-}$ exactly when the spontaneous magnetization vanishes (Lebowitz-Martin-Lof), which by Yang's formula happens exactly for $\beta J \le K_c$, and $\mu_\beta^{\pm}$ are extremal by FKG monotonicity. Prerequisites are DLR Gibbs measures on $\{-1, +1\}^{\mathbb{Z}^2}$, FKG and GKS inequalities, the Lebowitz classification of translation-invariant states via differentiability of the pressure, and Onsager's free energy.

## Sources

- [M. Aizenman, Translation invariance and instability of phase coexistence in the two dimensional Ising system, Commun. Math. Phys. 73 (1980) 83-94](https://doi.org/10.1007/BF01942696)
