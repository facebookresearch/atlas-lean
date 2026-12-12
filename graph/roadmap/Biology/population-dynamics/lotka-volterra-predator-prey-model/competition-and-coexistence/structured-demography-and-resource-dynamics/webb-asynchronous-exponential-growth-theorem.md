# Webb's asynchronous exponential growth theorem for structured populations

This node covers G. F. Webb's semigroup theorem (1985, 1987) establishing *asynchronous exponential growth* (AEG) for linear age-, size-, and maturity-structured population PDEs. A strongly continuous positive semigroup $(T(t))_{t \ge 0}$ on a Banach lattice $X$ (such as $L^1(0, \infty)$) with infinitesimal generator $A$ exhibits asynchronous exponential growth with intrinsic Malthusian parameter $\lambda_0 \in \mathbb{R}$ if there exists a strictly positive rank-one projection $P_0$ on $X$ such that

$$
\lim_{t \to \infty} e^{-\lambda_0 t}\, T(t) f = P_0 f \qquad \text{for every } f \in X.
$$

Webb proved that $(T(t))$ has AEG if and only if $\lambda_0$ is a strictly dominant, algebraically simple real eigenvalue of $A$ lying strictly above the essential growth bound $\omega_{\mathrm{ess}}(T)$ (with $\omega_{\mathrm{ess}}(T) < \lambda_0$ and no other spectral points on $\operatorname{Re} \lambda = \lambda_0$), generalizing the Sharpe–Lotka–Feller renewal theorem to general infinite-dimensional structured cell and demographic models.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of strongly continuous positive semigroups $(T(t))$ on $L^1$, essential growth bound $\omega_{\mathrm{ess}}(T)$, and asynchronous exponential growth (AEG).
2. Proof of Webb's spectral characterization theorem: AEG with rank-one projection $P_0$ holds iff $\omega_{\mathrm{ess}}(T) < s(A) = \lambda_0$, $\lambda_0$ is a simple pole of the resolvent with rank-one residue, and it is strictly dominant on the peripheral spectrum.
3. Application to the linear McKendrick–von Foerster age-structured semigroup and the Bell–Anderson size-structured cell-division semigroup.

## Sources

- G. F. Webb, *Theory of Nonlinear Age-Dependent Population Dynamics*, Marcel Dekker, New York, 1985.
- G. F. Webb, "An operator-theoretic formulation of asynchronous exponential growth", *Transactions of the American Mathematical Society* 303 (1987), 751–763.
