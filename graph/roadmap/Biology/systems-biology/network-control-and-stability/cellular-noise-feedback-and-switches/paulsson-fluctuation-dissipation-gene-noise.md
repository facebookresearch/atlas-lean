# Paulsson's fluctuation–dissipation decomposition of gene expression noise

This node covers J. Paulsson's unified fluctuation–dissipation theorem (2004, 2005) and the Swain–Elowitz–Siggia (2002) law-of-total-variance decomposition for stochastic gene expression. For any two-stage biochemical cascade (e.g., mRNA $X_1$ and protein $X_2$ with birth/death rates $R_i^{\pm}$, lifetimes $\tau_i$, logarithmic gains $H_{ij} = \partial \ln(R_i^- / R_i^+) / \partial \ln x_j$, and stationary means $\langle x_i \rangle$), the stationary Lyapunov (fluctuation–dissipation) matrix equation $M \eta + \eta M^{\mathsf T} + D = 0$ for normalized covariances $\eta_{ij} = \operatorname{Cov}(x_i, x_j)/(\langle x_i \rangle \langle x_j \rangle)$ yields the exact additive decomposition of normalized protein variance:

$$
\eta_{22} = \underbrace{\frac{1}{\langle x_2 \rangle H_{22}}}_{\text{intrinsic shot noise}} + \underbrace{\eta_{11}\,\left(\frac{H_{21}}{H_{22}}\right)^2\,\frac{\tau_1}{\tau_1 + \tau_2 / H_{22}}}_{\text{propagated / time-averaged extrinsic noise}}
$$

(under no feedback $H_{12} = 0$, and with exact feedback-damping modification when $H_{12} \ne 0$), showing how time averaging over the lifetime ratio $\tau_1 / (\tau_1 + \tau_2)$ filters upstream fluctuations.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Law of total variance decomposition $\eta_{\text{tot}}^2 = \eta_{\text{int}}^2 + \eta_{\text{ext}}^2$ for dual-reporter gene expression (Swain–Elowitz–Siggia, 2002).
2. Linearized fluctuation–dissipation (Lyapunov) equation $M \eta + \eta M^{\mathsf T} + D = 0$ for coupled stochastic birth–death networks.
3. Exact closed-form solution for the two-component cascade (both open-loop and feedback-regulated) establishing Paulsson's time-averaging and sensitivity-gain decomposition.

## Sources

- J. Paulsson, "Summing up the noise in gene networks", *Nature* 427 (2004), 415–418.
- P. S. Swain, M. B. Elowitz, and E. M. Siggia, "Intrinsic and extrinsic contributions to stochasticity in gene expression", *Proceedings of the National Academy of Sciences* 99 (2002), 12795–12800.
