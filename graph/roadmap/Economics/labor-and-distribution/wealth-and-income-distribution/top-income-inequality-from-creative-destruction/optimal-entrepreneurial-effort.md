
# Optimal entrepreneurial effort

In the [entrepreneur's problem](../../../not-yet-classified/jones-kim-entrepreneurs/is-hjbsolution.md), let $\Omega = 1 - \tau$ and $\kappa = \rho + \delta + \bar\delta$, and suppose

$$e^* = \Omega - \frac{\beta \kappa}{\varphi} > 0.$$

Suppose that $\log \psi_t$ and $V^w(t)$ are affine functions of $t$, as on a balanced growth path. Then, along the balanced growth path, optimal entrepreneurial effort is $e = e^*$, which does not depend on $x$ or $t$. The page assumes $e^* > 0$ and that $\log \psi_t$ and $V^w(t)$ are affine in $t$; Proposition 1 states the effort along a balanced growth path.

## Depends on

- [Entrepreneurs with geometric Brownian productivity](entrepreneurs-with-geometric-brownian-productivity.md)
- [Hamilton–Jacobi–Bellman equation of an entrepreneur](../../../not-yet-classified/jones-kim-entrepreneurs/is-hjbsolution.md)

## Proof depends on

The proof is a substitution; it cites no outside theorem.

For $V = \zeta_0 + \zeta_1 t + (\log x)/\kappa$, $x V_x = 1/\kappa$, $x^2 V_{xx} = -1/\kappa$ and $V_t = \zeta_1$. As a function of $e \in [0, \Omega)$, $\beta \log(\Omega - e) + \varphi e/\kappa$ is concave with derivative $-\beta/(\Omega - e) + \varphi/\kappa$, which vanishes at $e^*$, so the maximum is attained there. At $e = e^*$ the coefficient of $\log x$ on the right side is $1 - (\delta + \bar\delta)/\kappa = \rho/\kappa$, which matches $\rho V$. The remaining terms are affine in $t$, because $\log \psi_t$ and $V^w(t)$ are, and matching the coefficient of $t$ and the constant determines $\zeta_1$ and $\zeta_0$.

## Sources
- C. I. Jones and J. Kim, "A Schumpeterian model of top income inequality", *Journal of Political Economy* 126(5):1785–1826, 2018, <https://doi.org/10.1086/699190> (version read: the published article on the first author's site, <https://web.stanford.edu/~chadj/inequality.pdf>): Section IV.A, Proposition 1 and equation (13) (pp. 1799–1800); its proof is in the online Appendix D, which was not read. This page states the source's conclusion along the balanced growth path; the derivation in the proof is written out on this page.
