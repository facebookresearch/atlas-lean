# Paulsson's fluctuation–dissipation decomposition of gene expression noise

This node covers J. Paulsson's fluctuation–dissipation theorem for stochastic gene expression (2004, 2005) and the Swain–Elowitz–Siggia (2002) law-of-total-variance decomposition. Consider a two-stage biochemical cascade (for example mRNA $X_1$ and protein $X_2$) with birth and death rates $R_i^{\pm}$, lifetimes $\tau_i$, logarithmic gains $H_{ij} = \partial \ln(R_i^- / R_i^+) / \partial \ln x_j$, and stationary means $\langle x_i \rangle$. Within the linear-noise approximation, the normalized covariances $\eta_{ij} = \operatorname{Cov}(x_i, x_j)/(\langle x_i \rangle \langle x_j \rangle)$ solve the stationary Lyapunov (fluctuation–dissipation) matrix equation $M \eta + \eta M^{\mathsf T} + D = 0$, with drift matrix $M_{ij} = -H_{ij}/\tau_i$ and diffusion matrix $D = \operatorname{diag}\bigl(2/(\tau_1 \langle x_1 \rangle),\, 2/(\tau_2 \langle x_2 \rangle)\bigr)$. When $H_{11}, H_{22} > 0$ and $H_{12} H_{21} < H_{11} H_{22}$, so that $M$ is Hurwitz, the equation has a unique solution in closed form. Without feedback ($H_{12} = 0$) it gives $\eta_{11} = 1/(\langle x_1 \rangle H_{11})$ and the additive decomposition of normalized protein variance

$$
\eta_{22} = \underbrace{\frac{1}{\langle x_2 \rangle H_{22}}}_{\text{intrinsic shot noise}} + \underbrace{\eta_{11}\,\left(\frac{H_{21}}{H_{22}}\right)^2\,\frac{\tau_1}{\tau_1 + \tau_2 H_{11} / H_{22}}}_{\text{propagated / time-averaged upstream noise}},
$$

where the time-averaging factor is $\tau_1/(\tau_1 + \tau_2/H_{22})$ when $H_{11} = 1$ and $\tau_1/(\tau_1 + \tau_2)$ when also $H_{22} = 1$, showing how averaging over the downstream lifetime filters upstream fluctuations. With feedback ($H_{12} \ne 0$) the closed-form solution of the same equation modifies both terms.

## Depends on

- [Total noise splits into intrinsic and extrinsic parts](total-noise-sq-eq.md)
- [Stationary Lyapunov equation of the linear noise approximation](../linear-noise-approximation/stochastic-chemical-kinetics/stationary-lyapunov-equation-of-the-linear-noise-approximation.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The law of total variance decomposition $\eta_{\text{tot}}^2 = \eta_{\text{int}}^2 + \eta_{\text{ext}}^2$ for dual-reporter gene expression (Swain–Elowitz–Siggia, 2002), already stated on [Total noise splits into intrinsic and extrinsic parts](total-noise-sq-eq.md).
2. The linearized fluctuation–dissipation (Lyapunov) equation for reaction networks, already stated on [Stationary Lyapunov equation of the linear noise approximation](../linear-noise-approximation/stochastic-chemical-kinetics/stationary-lyapunov-equation-of-the-linear-noise-approximation.md), rewritten in Paulsson's normalized form $M \eta + \eta M^{\mathsf T} + D = 0$ with the $M$ and $D$ above.
3. Closed-form solution of the two-species equation (open-loop and feedback-regulated), establishing Paulsson's time-averaging and gain decomposition.

## Sources

- J. Paulsson, "Summing up the noise in gene networks", *Nature* 427 (2004), 415–418.
- J. Paulsson, "Models of stochastic gene expression", *Physics of Life Reviews* 2 (2005), 157–175.
- P. S. Swain, M. B. Elowitz, and E. M. Siggia, "Intrinsic and extrinsic contributions to stochasticity in gene expression", *Proceedings of the National Academy of Sciences* 99 (2002), 12795–12800.
