# Phase functions and oscillatory integrals

Let $U \subseteq \mathbb{R}^n$ ($n \ge 1$) be open and $N \ge 1$. A smooth real function $\varphi(x, \theta)$ on $U \times (\mathbb{R}^N \setminus \{0\})$ is a phase function if it is positively homogeneous of degree $1$ in $\theta$ and satisfies $(\nabla_x \varphi, \nabla_\theta \varphi) \neq (0, 0)$ everywhere on its domain.

Let $m \in \mathbb{R}$, $0 < \rho \le 1$, and $0 \le \delta < 1$, and write $\langle \theta \rangle = (1 + |\theta|^2)^{1/2}$. An amplitude $a \in S^m_{\rho,\delta}(U \times \mathbb{R}^N)$ is a smooth function $a \in C^\infty(U \times \mathbb{R}^N; \mathbb{C})$ such that for every compact $K \subseteq U$ and all multi-indices $\alpha \in \mathbb{N}^n$, $\beta \in \mathbb{N}^N$, there exists $C_{K,\alpha,\beta} \ge 0$ with

$$
|\partial_x^\alpha \partial_\theta^\beta a(x, \theta)| \le C_{K,\alpha,\beta} \langle \theta \rangle^{m - \rho |\beta| + \delta |\alpha|}
$$

for all $(x, \theta) \in K \times \mathbb{R}^N$ (equivalently with weight $1 + |\theta|$). The *conic support* of $a$ is the complement in $U \times (\mathbb{R}^N \setminus \{0\})$ of all $(x_0, \theta_0)$ admitting an open neighborhood $V$ of $x_0$ and an open cone $\Gamma \ni \theta_0$ where $a$ vanishes for $|\theta|$ large. Fix any $\chi \in \mathcal{S}(\mathbb{R}^N)$ (for instance $\chi \in C_c^\infty(\mathbb{R}^N)$) with $\chi(0) = 1$. The oscillatory integral $I_\varphi(a) \in \mathcal{D}'(U)$ is defined on $u \in C_c^\infty(U)$ by

$$
\langle I_\varphi(a), u \rangle = \lim_{\varepsilon \to 0^+} \iint_{U \times \mathbb{R}^N} e^{i \varphi(x, \theta)} a(x, \theta) \chi(\varepsilon \theta) u(x)\,dx\,d\theta,
$$

realized absolutely for large $k \in \mathbb{N}$ by $k$-fold integration by parts with a first-order operator $L$ satisfying ${}^t L(e^{i\varphi}) = e^{i\varphi}$ whose $\theta$-derivative coefficients lie in $S^0_{1,0}$ and whose $x$-derivative coefficients and zeroth-order term lie in $S^{-1}_{1,0}$.

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)

## Proof depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)
- [Non-stationary phase estimate](non-stationary-phase-estimate.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Section 7.8 and Definition 7.8.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
- Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators: An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994, Chapter 1, [DOI: 10.1017/cbo9780511721441](https://doi.org/10.1017/cbo9780511721441).
