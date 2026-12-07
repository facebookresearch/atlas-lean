# Periodicity criterion for impulsive equations

This page asks when a solution of an autonomous scalar impulsive differential equation is periodic. The impulses come at evenly spaced fixed times and multiply the state by a constant factor. The answer is given through the time-$\omega$ flow of the same equation without impulses.

**Setting.** Consider the autonomous scalar impulsive differential equation with impulses at fixed times and linear impulse maps,

$$\frac{dX}{dt} = g(X), \quad t \ne \tau_k, \qquad X(\tau_k^+) = (1+\alpha_k)\,X(\tau_k^-), \qquad X(0) = X_0 \in U,$$

with $g:U\to\mathbb R$ Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U\in\{\mathbb R_+,\mathbb R_-\}$ (so that $(1+\alpha)x\in U$ for all $x\in U$ and $\alpha>-1$, and the flow of $X'=g(X)$ stays in $U$; global Lipschitz continuity makes that flow defined for all times), and assume periodic impulses $\tau_k = k\omega$ ($\omega > 0$, $k=1,2,\dots$) of constant size $\alpha_k = \alpha > -1$. Write $X(\cdot\,;X_0,\alpha)$ for the solution started at $X_0$. It is periodic if there is $P>0$ with $X(t+P)=X(t)$ for all $t\ge 0$. Let $\varphi_\omega(X_0)$ be the time-$\omega$ flow of $X' = g(X)$ without impulses, that is, the value at time $\omega$ of the solution of $X'=g(X)$ with $X(0)=X_0$, and

$$\Gamma_\omega(X_0) = \frac{X_0}{\varphi_\omega(X_0)} - 1 \qquad (\varphi_\omega(X_0) \ne 0).$$

**Proposition (periodicity criterion).** For $X_0$ with $\varphi_\omega(X_0) \ne 0$, the solution $X(\cdot\,;X_0,\alpha)$ is periodic if and only if

$$\alpha = \Gamma_\omega(X_0),$$

i.e. the impulse exactly undoes the drift over one period: $(1+\alpha)\varphi_\omega(X_0) = X_0$. If $\varphi_\omega(X_0) = 0$, the solution is identically $0$ when $g(0) = 0$ and is never periodic when $g(0) \ne 0$.

## Expansion

Between impulses the solution follows the flow, and the impulse multiplies by $1+\alpha$, so $X(k\omega) = \big((1+\alpha)\varphi_\omega\big)^{k}(X_0)$. The fixed points of this map are the solutions of $\Gamma_\omega(X_0) = \alpha$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 3, Proposition 4, <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
