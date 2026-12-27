# Error of the Chebyshev–Galerkin method for $\alpha u - u'' = f$ with Dirichlet conditions

Let $I = (-1, 1)$, let $\omega(x) = (1 - x^2)^{-1/2}$ be the Chebyshev weight, write $(u, v)_\omega = \int_{-1}^{1} u v \, \omega \, dx$ and $\|v\|_\omega = (v, v)_\omega^{1/2}$, and let $L^2_\omega(I)$, $H^1_{0,\omega}(I)$ and the form $a_\omega(u, v) = \int_{-1}^{1} u' (v \omega)' \, dx$ be as on [Continuity and coercivity of the Chebyshev-weighted Dirichlet form](chebyshev-weighted-dirichlet-form-coercivity.md). For an integer $s \ge 0$ let $H^s_\omega(I)$ be the space of $u$ whose weak derivatives $u^{(k)}$, $0 \le k \le s$, lie in $L^2_\omega(I)$, with norm $\|u\|_{s,\omega} = \bigl(\sum_{k=0}^{s} \|u^{(k)}\|_\omega^2\bigr)^{1/2}$. For an integer $N \ge 1$ let $V_N = \{v \in \mathcal{P}_N : v(\pm 1) = 0\}$, where $\mathcal{P}_N$ is the space of real polynomials of degree at most $N$.

Let $\alpha \ge 0$ and let $s \ge 1$ be an integer. There is a constant $C > 0$ such that the following holds for every $N \ge 1$ and every $f \in L^2_\omega(I)$. Let $u \in H^1_{0,\omega}(I)$ satisfy

$$
\alpha (u, v)_\omega + a_\omega(u, v) = (f, v)_\omega \qquad \text{for every } v \in H^1_{0,\omega}(I),
$$

the weak form of $\alpha u - u'' = f$ on $I$ with $u(\pm 1) = 0$, and let the Chebyshev–Galerkin approximation $u_N \in V_N$ satisfy

$$
\alpha (u_N, v)_\omega + a_\omega(u_N, v) = (f, v)_\omega \qquad \text{for every } v \in V_N .
$$

If $u \in H^s_\omega(I)$, then

$$
\|u - u_N\|_\omega + N^{-1} \, \|u - u_N\|_{1,\omega} \le C \, N^{-s} \, \|u\|_{s,\omega} .
$$

Since $a_\omega(w, v) = -(w'', v)_\omega$ for $w, v \in V_N$, the discrete equations read $\alpha (u_N, v)_\omega - (u_N'', v)_\omega = (f, v)_\omega$ for $v \in V_N$. For $N = 1$ the space $V_1$ is $\{0\}$ and $u_1 = 0$.

## Depends on

- [Continuity and coercivity of the Chebyshev-weighted Dirichlet form](chebyshev-weighted-dirichlet-form-coercivity.md)
- [Solution of a coercive variational problem](../../discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/variational-solution.md)
- [Galerkin solution](../../discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/galerkin-solution.md)

## Proof depends on

- [Continuity and coercivity of the Chebyshev-weighted Dirichlet form](chebyshev-weighted-dirichlet-form-coercivity.md)
- [Error of the projection associated with the Chebyshev-weighted Dirichlet form](chebyshev-dirichlet-form-projection-error.md)
- [Error of the weighted $H^1_0$ Jacobi projection](jacobi-weighted-h10-projection-error.md)
- [Céa's lemma, infimum form](../../discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/norm-sub-galerkin-solution-le-i-inf.md)
- [Aubin–Nitsche lemma, infimum form](../../discretization-of-differential-equations/finite-element-methods/aubin-nitsche-lemma/aubin-nitsche-core.md), for the $L^2_\omega$ part by duality.

## Remarks

The source's claims beyond the statement above. Shen states the same estimate for the tensor-product Chebyshev–Galerkin approximation of $\alpha u - \Delta u = f$ on $(-1, 1)^d$ with $d = 2$ or $3$, homogeneous Dirichlet data and the weight $\prod_{i=1}^{d} (1 - x_i^2)^{-1/2}$ (Section 2, (2.1)–(2.3), p. 75).

## Sources

- J. Shen, [*Efficient spectral-Galerkin method II. Direct solvers of second and fourth order equations by using Chebyshev polynomials*](https://www.math.purdue.edu/~shen7/pub/ChebyshevG.pdf), SIAM J. Sci. Comput. 16 (1995), 74–87, Section 2, (2.1)–(2.3), p. 75, which states the estimate as known and refers for it to C. Canuto, M. Y. Hussaini, A. Quarteroni and T. A. Zang, *Spectral Methods in Fluid Dynamics*, Springer, 1988 (listed as 1987 in the source's references) (not read; unverified). The source prints the factor $N$ in front of $\|u - u_N\|_{1,\omega}$ in (2.3); it calls the estimate optimal, and the optimal rate in $H^1_\omega$ is $N^{1-s}$, so the page reads the factor as $N^{-1}$.
- J. Shen and T. Tang, [*Spectral and High-Order Methods with Applications*](https://www.math.purdue.edu/~shen7/sp_intro12/book.pdf), Science Press, Beijing, 2006, Section 3.7, Definition 3.7.1 with (3.7.13) and Lemma 3.7.3 with (3.7.14), p. 135, for the case $\alpha = 0$, and (3.7.19), p. 136, for $a_\omega(u_N, v) = -(u_N'', v)_\omega$ on polynomials vanishing at $\pm 1$.
