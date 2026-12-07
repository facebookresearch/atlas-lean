# Convergence to the nearest periodic solution

This page describes the long-time behaviour of a solution of an autonomous scalar impulsive differential equation with periodic impulses of constant linear size. It asks which periodic solution, if any, a given solution approaches, and how the stability of a periodic solution can be read from one function of the initial value.

**Setting.** Consider the autonomous scalar impulsive differential equation with impulses at fixed times and linear impulse maps,

$$\frac{dX}{dt} = g(X), \quad t \ne \tau_k, \qquad X(\tau_k^+) = (1+\alpha_k)\,X(\tau_k^-), \qquad X(0) = X_0 \in U,$$

with $g:U\to\mathbb R$ Lipschitz continuous on $U$, where either $U=\mathbb R$, or $g(0)=0$ and $U\in\{\mathbb R_+,\mathbb R_-\}$ (so that $(1+\alpha)x\in U$ for all $x\in U$ and $\alpha>-1$, and the flow of $X'=g(X)$ stays in $U$; global Lipschitz continuity makes that flow defined for all times), and assume periodic impulses $\tau_k = k\omega$ ($\omega > 0$, $k=1,2,\dots$) of constant size $\alpha_k = \alpha > -1$. Write $X(\cdot\,;X_0,\alpha)$ for the solution started at $X_0$. Let $\varphi_\omega(X_0)$ be the time-$\omega$ flow of $X' = g(X)$ without impulses (a strictly increasing bijection of $U$), that is, the value at time $\omega$ of the solution of $X'=g(X)$ with $X(0)=X_0$, and

$$\Gamma_\omega(X_0) = \frac{X_0}{\varphi_\omega(X_0)} - 1 \qquad (\varphi_\omega(X_0) \ne 0).$$

A periodic solution $X(\cdot\,;X_*,\alpha)$ is attractive on an interval $I$ if, for every $X_0\in I$, the sequence $|X(k\omega;X_0,\alpha)-X_*|$ decreases and converges to $0$. It is repulsive on $I$ if, for every $X_0\in I$, that sequence increases.

**Lemma (convergence).** Let $\gamma_{\omega,\alpha}(x) = (1+\alpha)\varphi_\omega(x) - x$, so that $X(k\omega)$ is the orbit of the increasing map $x \mapsto (1+\alpha)\varphi_\omega(x)$. If $\gamma_{\omega,\alpha}(X_0) > 0$, the solution converges to the periodic solution started at the smallest zero of $\gamma_{\omega,\alpha}$ above $X_0$, or diverges to $+\infty$ if there is none; symmetrically for $\gamma_{\omega,\alpha}(X_0) < 0$. Consequently the periodic solution through $X_*$ with $\Gamma_\omega(X_*) = \alpha$ is attractive or repulsive according to the sign changes of $\Gamma_\omega - \alpha$ at $X_*$.

## Expansion

Between impulses the solution follows the flow, and the impulse multiplies by $1+\alpha$, so $X(k\omega) = \big((1+\alpha)\varphi_\omega\big)^{k}(X_0)$. An increasing one-dimensional map has only monotone orbits, which converge to the nearest fixed point in the direction of motion. Fixed points are the solutions of $\Gamma_\omega(X_0) = \alpha$. The number and stability of periodic solutions therefore reduce to the level sets of the single function $\Gamma_\omega$.

## Sources

- Simon Girel and Fabien Crauste, "Existence and stability of periodic solutions of an impulsive differential equation and application to CD8 T-cell differentiation", arXiv:1803.01674 (2018), Section 3, Lemma 3 and the remark after Definition 3, <https://doi.org/10.48550/arXiv.1803.01674>. Published version: Journal of Mathematical Biology, Springer Verlag (Germany), 2018, pp.1-32.
