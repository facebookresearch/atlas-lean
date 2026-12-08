# Spatial Staver–Levin model keeps ODE stability

This page concerns the spatially extended Staver–Levin model of grass, savanna saplings, savanna trees and forest trees with nonlocal fire spread and seed dispersal. It asks whether a stable equilibrium of the non-spatial model can lose stability once these spatial interactions are added, so that fire and seed dispersal alone would form patterns.

**Model.** Let $G, S, T, F \ge 0$ be the local proportions of grass, savanna saplings, savanna trees and forest trees at $x \in \mathbb R$, with $G + S + T + F = 1$. Fire spreads from burning grass with kernel $w$; forest and savanna seeds disperse with kernels $J_F, J_T$. Here $*$ denotes convolution on $\mathbb R$, $(J * F)(x) = \int_{\mathbb R} J(x-y)F(y)\,dy$. The spatial Staver–Levin model is

$$\begin{aligned}
\partial_t G &= \mu S + \nu T + \phi(w * G)F - \alpha G(J_F * F) - \beta G(J_T * T),\\
\partial_t S &= -\mu S - \omega(w * G)S - \alpha S(J_F * F) + \beta G(J_T * T),\\
\partial_t T &= -\nu T + \omega(w * G)S - \alpha T(J_F * F),\\
\partial_t F &= \alpha(G + S + T)(J_F * F) - \phi(w * G)F,
\end{aligned}$$

where $\mu, \nu, \alpha, \beta > 0$ are constants. The constants $\alpha$ and $\beta$ are the strengths of forest-tree and savanna-tree invasion by seed dispersal, and $\mu$ and $\nu$ are the rates at which saplings and savanna trees return to grass. The kernels are even probability densities (H1: non-negative with integral $1$; H2: $J(-x) = J(x)$). The fire responses $\omega$ (sapling recruitment) and $\phi$ (forest mortality) are step functions (scaled and shifted Heaviside functions) of flammable cover with thresholds $\theta_1, \theta_2 \in (0,1)$ (H3).

The non-spatial Staver–Levin model is the system of ordinary differential equations for $x$-independent proportions obtained by replacing $w * G$, $J_F * F$ and $J_T * T$ by $G$, $F$ and $T$. By (H1), each of its equilibria is a spatially homogeneous (constant in $x$) equilibrium of the spatial model. Such an equilibrium is locally asymptotically stable in the spatial model when every small perturbation of it decays.

**Proposition.** Every locally asymptotically stable equilibrium of the non-spatial Staver–Levin model is a locally asymptotically stable homogeneous equilibrium of the spatial model, for all kernels satisfying (H1–H2) and fire responses satisfying (H3).

## Expansion

Linearizing at a homogeneous state and taking Fourier transforms replaces each convolution by multiplication with $\hat J(\xi) = \int_{\mathbb R} J(x)e^{i\xi x}\,dx$, where $\hat J(0) = 1$, $|\hat J(\xi)| \le 1$, $\hat J$ is even and $\hat J(\xi) \to 0$ (Riemann–Lebesgue). With step-function fire responses the derivatives of $\phi, \omega$ vanish, so fire enters the linearization only through its level. Every Fourier mode then has growth rates dominated by those of the $\xi = 0$ mode, and this gives the result.

## Sources

- D. Patterson, S. Levin, A. C. Staver, J. Touboul, "Pattern formation in mesic savannas", Bulletin of Mathematical Biology 86 (2023) 3, Proposition 1, <https://doi.org/10.1007/s11538-023-01231-7>, PMCID PMC10682166.
