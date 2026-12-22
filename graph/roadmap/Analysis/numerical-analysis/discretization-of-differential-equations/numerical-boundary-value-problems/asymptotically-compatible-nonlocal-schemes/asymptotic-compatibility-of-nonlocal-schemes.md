# Asymptotic compatibility of nonlocal discretizations

A family of convergent numerical approximations $\{u_{\delta, h}\}$ to a horizon-$\delta$ nonlocal problem with local limit $u_0$ is asymptotically compatible if $\|u_{\delta, h} - u_0\|_X \to 0$ along every joint refinement path $(h, \delta) \to (0, 0)$, regardless of the ratio $\delta / h$.

Let $(X, \|\cdot\|_X)$ be a normed space (typically $L^2(\Omega)$), let $\{P_\delta\}_{\delta > 0}$ be a family of well-posed nonlocal volume-constrained problems with unique solutions $u_\delta \in X$, and let $P_0$ be its classical local limit problem with unique solution $u_0 \in X$ satisfying $\lim_{\delta \to 0^+} \|u_\delta - u_0\|_X = 0$. For each mesh size $h > 0$ and horizon $\delta > 0$, let $u_{\delta, h} \in X$ denote the numerical solution of a discretization $P_{\delta, h}$ of $P_\delta$.

**(1) Fixed-horizon convergence.** The family $\{P_{\delta, h}\}$ is convergent for fixed $\delta > 0$ if $\lim_{h \to 0^+} \|u_{\delta, h} - u_\delta\|_X = 0$ for each fixed $\delta > 0$.

**(2) Asymptotic compatibility (AC).** A family $\{P_{\delta, h}\}$ that is convergent for fixed $\delta > 0$ in the sense of (1) is asymptotically compatible (AC) in $X$ if for every sequence $\{(\delta_n, h_n)\}_{n \ge 1} \subset (0, \infty)^2$ with $\delta_n \to 0$ and $h_n \to 0$,

$$
\lim_{n \to \infty} \|u_{\delta_n, h_n} - u_0\|_X = 0.
$$

In particular, an AC scheme converges to the correct local limit $u_0$ along every scaling regime: fixed ratio $\delta_n / h_n = r > 0$, vanishing ratio $\delta_n = o(h_n)$, and growing ratio $h_n = o(\delta_n)$. A scheme that is convergent for each fixed $\delta > 0$ yet fails along some fixed ratio $\delta_n / h_n = r$ is not asymptotically compatible.

## Depends on

- [Well-posedness of nonlocal volume-constrained boundary-value problems](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/nonlocal-volume-constrained-bvp-well-posedness.md)
- [Local limit of nonlocal volume-constrained diffusion](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/nonlocal-vector-calculus-and-peridynamics/bbm-local-limit-of-nonlocal-diffusion-solutions.md)

## Proof depends on

None.

## Sources

- [X. Tian and Q. Du, *Asymptotically Compatible Schemes and Applications to Robust Discretization of Nonlocal Models*, SIAM J. Numer. Anal. 52(4) (2014), 1641–1665](https://doi.org/10.1137/130942644), Section 2, Definition 2.1.
- [X. Tian and Q. Du, *Asymptotically Compatible Schemes for Robust Discretization of Parametrized Problems with Applications to Nonlocal Models*, SIAM Review 62(1) (2020), 199–227](https://doi.org/10.1137/19m1296720), Section 2.3, Definition 2.9.
