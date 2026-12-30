# Analytic test spaces for the Kuramoto equation

For $H=L^2(\mathbb R,g(\omega)\,d\omega;\mathbb C)$ use the following spaces $X_+$ of tests, identified by restriction to the real axis. Holomorphy on a closed half-plane includes analytic extension across each finite boundary point.

- For the standard Gaussian $g(\omega)=e^{-\omega^2/2}/\sqrt{2\pi}$, take $X_+=\operatorname{Exp}_+$. For integers $\beta\ge 0$ and $n\ge 1$, $\operatorname{Exp}_+(\beta,n)$ consists of holomorphic functions on $\operatorname{Im}z\ge -1/n$ with finite norm

    $$
    \|\phi\|_{\beta,n}=\sup_{\operatorname{Im}z\ge -1/n}e^{-\beta|z|}|\phi(z)|.
    $$

    Take the inductive limit over $n$ to get $\operatorname{Exp}_+(\beta)$, then over $\beta$ to get $\operatorname{Exp}_+$. Thus a test needs a bound for some strip and some exponential growth rate, not for all of them.
- For an even, bounded rational probability density $g$ strictly decreasing on $[0,\infty)$, take $X_+=H_+$, the bounded holomorphic functions on the closed upper half-plane with the supremum norm.

Reflect by $\phi^*(z)=\overline{\phi(\bar z)}$ to obtain $X_-$ with the transported topology. In the triple $(X_-,H,X_-')$, the last space is the continuous antilinear dual. Its weak topology is pointwise convergence on $X_-$. Use the canonical map

$$
\langle\iota(q)\mid\phi^*\rangle=(q,\phi^*)=\int_{\mathbb R}q(\omega)\phi(\omega)g(\omega)\,d\omega.
$$

The term *rigged Hilbert space* requires $X_-$ to be continuously and densely included in $H$. The rational case uses the degenerate version of the triple, without assuming that $\iota$ is injective.

## Depends on

- [Weighted space and inner product for the phase modes](kuramoto-mode-operators.md)

## Proof depends on

None.

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), §§4.2–4.3, (4.13)–(4.15), (4.24), Definitions 5.1–5.2, (5.4), (5.7) and start of §5.3.
