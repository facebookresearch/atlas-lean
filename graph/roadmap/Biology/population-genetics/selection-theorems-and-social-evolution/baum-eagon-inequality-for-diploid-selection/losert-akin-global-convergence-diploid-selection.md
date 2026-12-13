# Losert–Akin global convergence theorem for diploid selection

This node covers the theorem of V. Losert and E. Akin (1983) (and independently Yu. I. Lyubich, G. D. Maistrovskii, and Yu. G. Ol'khovskii, 1980) proving global convergence to a single equilibrium for discrete-time single-locus multiallelic diploid viability selection. Let $W = (w_{ij})$ be an $n \times n$ real symmetric matrix with nonnegative entries (not all zero on the support of the initial state) and consider the discrete-time selection map on $\Delta^{n-1}$:

$$
(Tx)_i = \frac{x_i (Wx)_i}{x^{\mathsf T} W x}.
$$

Although the Baum–Eagon inequality ensures that mean fitness $\bar{w}(x) = x^{\mathsf T} W x$ increases strictly except at fixed points (so every $\omega$-limit set consists of equilibria), when $W$ is degenerate the equilibrium set can contain continua of fixed points. Losert and Akin proved that for every initial distribution $x(0) \in \Delta^{n-1}$ with $\bar{w}(x(0)) > 0$, the trajectory $x(t) = T^t(x(0))$ converges as $t \to \infty$ to a single point $x^* \in \Delta^{n-1}$ (its $\omega$-limit set is always a singleton).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Review of the discrete-time multiallelic diploid selection map $T$ on $\Delta^{n-1}$ and the Baum–Eagon / Kingman strict monotonicity of $\bar{w}(x) = x^{\mathsf T} W x$.
2. Analysis of the non-isolated equilibrium manifold $E = \{x \in \Delta^{n-1} : Tx = x\}$ when $W$ is singular, including the local Lyapunov/entropic barrier estimates along faces.
3. Proof that the $\omega$-limit set $\omega(x(0))$ cannot contain two distinct fixed points, establishing $\lim_{t\to\infty} T^t(x(0)) = x^*$ for every initial state.

## Sources

- V. Losert and E. Akin, "Dynamics of games and genes: discrete versus continuous time", *Journal of Mathematical Biology* 17 (1983), 241–251.
- Yu. I. Lyubich, G. D. Maistrovskii, and Yu. G. Ol'khovskii, "Selection-induced convergence to equilibrium in a single-locus autosomal population", *Problems of Information Transmission* 16 (1980), 66–75.
