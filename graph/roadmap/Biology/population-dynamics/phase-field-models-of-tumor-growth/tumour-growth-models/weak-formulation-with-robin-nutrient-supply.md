# Weak formulation with Robin nutrient supply

Let $\Omega\subseteq\mathbb R^d$, $\Gamma=\partial\Omega$, and write $H^1=H^1(\Omega)$. Use the time interval $(0,T)$. The real coefficients are $\lambda_p,\lambda_a,\lambda_c,\chi_\varphi,\chi_\sigma,A,B,K$; the mobilities $m,n$, interpolation function $h$ and potential $\Psi$ are real functions of one real variable. The data are the initial fields $\varphi_0,\sigma_0$ on $\Omega$ and the boundary supply $\sigma_\infty$ on $(0,T)\times\Gamma$.

A weak solution consists of an order parameter $\varphi$, chemical potential $\mu$ and nutrient concentration $\sigma$, with witnesses for their weak spatial derivatives up to order one, satisfying

$$
\varphi,\mu,\sigma\in L^2(0,T;H^1),\qquad
\varphi,\sigma\in H^1(0,T;(H^1)^*),\qquad
\varphi(0)=\varphi_0,\quad\sigma(0)=\sigma_0.
$$

Here the weak time derivatives have square-integrable dual norms. The initial conditions are encoded by integration by parts: for $u=\varphi,\sigma$ with corresponding $u_0\in L^2(\Omega)$, every $z\in H^1$ and every smooth $\theta$ compactly supported in $(-\infty,T)$,

$$
-\int_0^T\theta'(t)\int_\Omega u(t)z\,dx\,dt-\theta(0)\int_\Omega u_0 z\,dx
=\int_0^T\theta(t)\langle\partial_t u(t),z\rangle\,dt.
$$

At almost every time, $\sigma$ has a trace $s$ on $\Gamma$, and the following identities hold for every $z\in H^1$ (with trace $g$ in the last identity):

$$
\begin{aligned}
\langle \partial_t\varphi,z\rangle
 &=\int_\Omega\big[-m(\varphi)\nabla\mu\cdot\nabla z+(\lambda_p\sigma-\lambda_a)h(\varphi)z\big]\,dx,\\
\int_\Omega \mu z\,dx
 &=\int_\Omega\big[A\Psi'(\varphi)z+B\nabla\varphi\cdot\nabla z-\chi_\varphi\sigma z\big]\,dx,\\
\langle \partial_t\sigma,z\rangle
 &=\int_\Omega\big[-n(\varphi)(\chi_\sigma\nabla\sigma-\chi_\varphi\nabla\varphi)\cdot\nabla z-\lambda_c\sigma h(\varphi)z\big]\,dx\\
 &\quad+\int_\Gamma K(\sigma_\infty-s)g\,d\mathcal H^{d-1}.
\end{aligned}
$$

The tests in the three equations are independent. Traces are limits in $L^2(\Gamma)$ of boundary restrictions of compactly supported smooth functions on $\mathbb R^d$ converging to the given field in $H^1$. Surface measure is normalized Hausdorff measure of dimension $d-1$ (truncated to zero for $d=0$). For arbitrary inputs the derivative at a point of nondifferentiability and the integral of a nonintegrable function are taken to be zero.

## Depends on

- [Euclidean space](../../../../Analysis/function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev functions and their weak derivative witnesses](../../../cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-sobolev-witness.md)
- [Bochner spaces of Sobolev functions](../../../cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-bochner-sobolev.md)
- [Weak time derivatives in a dual space with initial values](../../../cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-weak-time-deriv-dual.md)
- [Boundary surface measure](../../../cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/surface-measure.md)
- [Sobolev boundary trace](../../../cancer-genomics/branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/is-trace-on.md)

## Sources

- Harald Garcke and Kei Fong Lam, *Well-posedness of a Cahn–Hilliard system modelling tumour growth with chemotaxis and active transport*, [arXiv:1511.06143v2](https://arxiv.org/abs/1511.06143v2) (2016), system (1.1), Definition 2.1, (2.6a)–(2.6c), p. 7. The arXiv listing for v2, dated 25 May 2016, reports acceptance for publication (listing read 19 December 2026).
