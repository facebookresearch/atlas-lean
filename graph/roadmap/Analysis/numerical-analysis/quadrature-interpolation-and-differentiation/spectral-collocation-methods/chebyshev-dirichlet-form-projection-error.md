# Error of the projection associated with the Chebyshev-weighted Dirichlet form

Let $I = (-1, 1)$, let $\omega(x) = (1 - x^2)^{-1/2}$ be the Chebyshev weight, let $H^1_{0,\omega}(I)$ and the form $a_\omega(u, v) = \int_{-1}^{1} u' (v \omega)' \, dx$ be as on [Continuity and coercivity of the Chebyshev-weighted Dirichlet form](chebyshev-weighted-dirichlet-form-coercivity.md), and for real $a$ write $\|v\|_{\omega^{a,a}} = \bigl(\int_{-1}^{1} v^2 (1 - x^2)^a \, dx\bigr)^{1/2}$, so that $\|v\|_\omega = \|v\|_{\omega^{-1/2,-1/2}}$. Put $\|v\|_{0,\omega} = \|v\|_\omega$ and $\|v\|_{1,\omega} = \bigl(\|v\|_\omega^2 + \|v'\|_\omega^2\bigr)^{1/2}$. For an integer $m \ge 1$ let

$$
H^m_{\omega^{-3/2,-3/2},*}(I) = \bigl\{ u : \partial_x^k u \in L^2_{\omega^{k-3/2,\,k-3/2}}(I) \text{ for } 0 \le k \le m \bigr\}.
$$

For an integer $N \ge 1$ let $X_N = \{v \in \mathcal{P}_N : v(\pm 1) = 0\}$, where $\mathcal{P}_N$ is the space of real polynomials of degree at most $N$. By the coercivity of $a_\omega$, each $u \in H^1_{0,\omega}(I)$ has exactly one $\tilde\pi_N u \in X_N$ with

$$
a_\omega\bigl(u - \tilde\pi_N u, v\bigr) = \int_{-1}^{1} \bigl(u - \tilde\pi_N u\bigr)'(x) \, \bigl(v \omega\bigr)'(x) \, dx = 0 \qquad \text{for every } v \in X_N .
$$

Then for every integer $m \ge 1$ there is a constant $C > 0$ such that for every integer $N \ge m$, every $u \in H^1_{0,\omega}(I) \cap H^m_{\omega^{-3/2,-3/2},*}(I)$ and $\nu \in \{0, 1\}$,

$$
\bigl\| u - \tilde\pi_N u \bigr\|_{\nu,\omega} \le C \, N^{\nu - m} \, \|\partial_x^m u\|_{\omega^{m-3/2,\,m-3/2}} .
$$

## Depends on

- [Continuity and coercivity of the Chebyshev-weighted Dirichlet form](chebyshev-weighted-dirichlet-form-coercivity.md)

## Proof depends on

- [Continuity and coercivity of the Chebyshev-weighted Dirichlet form](chebyshev-weighted-dirichlet-form-coercivity.md)
- [Error of the weighted $H^1_0$ Jacobi projection](jacobi-weighted-h10-projection-error.md), in the case $\alpha = \beta = -\tfrac{1}{2}$.
- [Hardy-type inequality for the Chebyshev weight](chebyshev-weight-hardy-inequality.md), for the bound $\|v\|_{1,\omega} \le C \|v'\|_\omega$ on $H^1_{0,\omega}(I)$, since $\omega \le (1 + x^2) \, \omega^5$.
- Weighted $H^2$ regularity for the Dirichlet problem $-\varphi'' = g$, $\varphi(\pm 1) = 0$: $\|\varphi\|_{2,\omega} \le C \|g\|_\omega$, used in the duality argument for $\nu = 0$ (Shen and Tang, (3.7.15)–(3.7.17)).

## Sources

- J. Shen and T. Tang, [*Spectral and High-Order Methods with Applications*](https://www.math.purdue.edu/~shen7/sp_intro12/book.pdf), Science Press, Beijing, 2006, Section 1.8, (1.8.1)–(1.8.2), p. 61, and Section 3.7, Definition 3.7.1 with (3.7.13), p. 135, and Lemma 3.7.3 with (3.7.14) and its proof, (3.7.15)–(3.7.17), pp. 135–136.
