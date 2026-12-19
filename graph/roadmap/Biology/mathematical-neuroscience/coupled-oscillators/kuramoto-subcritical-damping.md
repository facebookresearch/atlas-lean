# Subcritical damping in the nonlinear Kuramoto equation

Let $0<K<K_c=2/(\pi g(0))$. Use one of the following frequency densities and sets of upper tests $Y$:

- the standard Gaussian, with $Y=\operatorname{Exp}_+(\beta)$ for a fixed integer $\beta\ge0$;
- an even, bounded rational probability density strictly decreasing on $[0,\infty)$, with $Y=H_+$.

There is $\delta>0$ (allowed to depend on $g,K$ and, in the Gaussian case, $\beta$) such that the following holds. Start the continuum flow from any probability measure $h$ on the phase circle independent of frequency with

$$
|h_j|=\left|\int_{\mathbb T} e^{ij\theta} h(d\theta)\right|\le\delta
\qquad(j=1,2,\ldots).
$$

For each $\phi\in Y$ the positive modes tend to zero uniformly in their index in the following pairing:

$$
\lim_{t\to\infty}\sup_{j\ge1}
\left|\int_{\mathbb R} Z_j(t,\omega)\phi(\omega)g(\omega)\,d\omega\right|=0.
$$

The integral is $\langle\iota(Z_j)\mid\phi^*\rangle$, with the frequency weight as in the dual norm estimate. The order parameter $\eta(t)$ decays exponentially: there are $C,a>0$ such that $|\eta(t)|\le C e^{-at}$ for all sufficiently large $t$. The statement concerns tested modes, not convergence in the norm of $L^2(g\,d\omega)$.

## Depends on

- [Continuum Kuramoto flow and order parameter](continuum-kuramoto-flow.md)
- [Analytic test spaces](kuramoto-test-spaces.md)

## Proof depends on

- [Kuramoto moment hierarchy](kuramoto-moment-hierarchy.md)
- [Range of the test pairing](kuramoto-test-pairing.md)
- [Resonance expansion of the linearized flow](kuramoto-resonance-expansion.md)
- [Mode estimates for the Gaussian nonlinear flow](kuramoto-gaussian-mode-estimates.md)

## Sources

- H. Chiba, [A proof of the Kuramoto conjecture for a bifurcation structure of the infinite dimensional Kuramoto model](https://arxiv.org/abs/1008.0249v2), *Ergodic Theory and Dynamical Systems* 35 (2015), Theorem 1.2, (3.7), (5.35), (6.1)–(6.5), Theorem 6.1, its rational-case paragraph and proof, especially the weighted pairing following (6.8) and (6.10)–(6.11).
