# Keel–Tao abstract Strichartz estimate

Any family of operators $U(t) : H \to L^2(X)$ satisfying uniform $L^2$ energy bounds and $|t-s|^{-\sigma}$ dispersive decay obeys homogeneous, dual, and retarded Strichartz estimates for all sharp $\sigma$-admissible pairs, including the endpoint, and for all $\sigma$-admissible pairs when the decay is truncated.

Let $H$ be a Hilbert space, let $(X, \mu)$ be a $\sigma$-finite measure space, and let $\sigma > 0$. Suppose $(U(t))_{t \in \mathbb{R}}$ is a family of bounded linear operators $U(t) : H \to L^2(X, \mu)$ (weakly measurable in $t$) satisfying:

1. **Energy estimate:** there exists $C_0 > 0$ such that $\|U(t) f\|_{L^2(X)} \le C_0 \|f\|_H$ for all $t \in \mathbb{R}$ and $f \in H$;
2. **Dispersive decay:** there exists $C_1 > 0$ such that for all $t \neq s$ in $\mathbb{R}$ and all $g \in L^1(X) \cap L^2(X)$,

$$\|U(t) U(s)^* g\|_{L^\infty(X)} \le C_1 |t - s|^{-\sigma} \|g\|_{L^1(X)}.$$

Then for every pair of sharp $\sigma$-admissible exponents $(q, r)$ and $(\tilde{q}, \tilde{r})$ (with Hölder conjugates $\tilde{q}', \tilde{r}'$), there exists $C > 0$ depending only on $C_0, C_1, \sigma, q, r, \tilde{q}, \tilde{r}$ such that:

$$\|U(t) f\|_{L^q_t(\mathbb{R}; L^r_x(X))} \le C \|f\|_H,$$

$$\left\| \int_{\mathbb{R}} U(s)^* F(s)\,ds \right\|_H \le C \|F\|_{L^{\tilde{q}'}_t(\mathbb{R}; L^{\tilde{r}'}_x(X))},$$

$$\left\| \int_{s < t} U(t) U(s)^* F(s)\,ds \right\|_{L^q_t(\mathbb{R}; L^r_x(X))} \le C \|F\|_{L^{\tilde{q}'}_t(\mathbb{R}; L^{\tilde{r}'}_x(X))}.$$

If instead the dispersive bound holds in the truncated form $\|U(t) U(s)^* g\|_{L^\infty(X)} \le C_1 (1 + |t - s|)^{-\sigma} \|g\|_{L^1(X)}$, then the same three estimates hold for all $\sigma$-admissible pairs $(q, r)$ and $(\tilde{q}, \tilde{r})$.

The non-endpoint range $q > 2$ follows from the $T T^*$ method, and Hardy–Littlewood–Sobolev fractional integration; the endpoint $(2, 2\sigma/(\sigma - 1))$ for $\sigma > 1$ is proved by dyadic temporal decomposition of the bilinear form and real interpolation.

## Depends on

- [Strichartz admissible exponent pair](strichartz-admissible-pair.md)

## Proof depends on

- [Strichartz admissible exponent pair](strichartz-admissible-pair.md)

## Sources

- M. Keel and T. Tao, *Endpoint Strichartz estimates*, Amer. J. Math. 120(5) (1998), 955–980, Theorem 1.2, [DOI: 10.1353/ajm.1998.0039](https://doi.org/10.1353/ajm.1998.0039).
