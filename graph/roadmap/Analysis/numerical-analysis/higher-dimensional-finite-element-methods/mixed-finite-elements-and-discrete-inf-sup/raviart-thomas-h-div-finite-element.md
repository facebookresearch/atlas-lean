# Raviart–Thomas H(div)-conforming finite element and commuting diagram

The Raviart–Thomas space $\mathrm{RT}_k(T)$ on a $d$-simplex is unisolvent under normal-flux face moments and interior moments, assembles into an $H(\operatorname{div})$-conforming finite-element space, and satisfies an exact commuting diagram with the $L^2$ projection.

Let $d \in \{2, 3\}$, let $k \ge 0$ be an integer, and let $T \subset \mathbb{R}^d$ be a nondegenerate $d$-simplex. Define the Raviart–Thomas polynomial space

$$
\mathrm{RT}_k(T) = [\mathcal{P}_k(T)]^d + \mathbf{x} \,\mathcal{P}_k(T),
$$

whose dimension is $(k + 1)(k + 3)$ for $d = 2$ and $\frac{1}{2}(k + 1)(k + 2)(k + 4)$ for $d = 3$. Define the degrees of freedom $\Sigma_k^{\mathrm{RT}}(T)$ by:

1. face normal moments $\int_F (\mathbf{q} \cdot \mathbf{n}_F) p\,ds$ for every $(d-1)$-face $F \subset \partial T$ and each $p$ in a fixed basis of $\mathcal{P}_k(F)$;
2. interior moments $\int_T \mathbf{q} \cdot \mathbf{r}\,dx$ for each $\mathbf{r}$ in a fixed basis of $[\mathcal{P}_{k-1}(T)]^d$ (omitted when $k = 0$).

Matching these moments is the same as matching the moments against every test polynomial in those spaces.

Then $(T, \mathrm{RT}_k(T), \Sigma_k^{\mathrm{RT}}(T))$ is unisolvent, normal traces across inter-element faces are determined by face degrees of freedom so the assembled space $\mathrm{RT}_k(\mathcal{T}_h)$ is $H(\operatorname{div}; \Omega)$-conforming with $\operatorname{div}(\mathrm{RT}_k(\mathcal{T}_h)) \subseteq \mathcal{P}_k^{\mathrm{disc}}(\mathcal{T}_h)$, and the canonical Raviart–Thomas interpolant $\Pi_h^{\mathrm{RT}}$ commutes with divergence and the $L^2$ orthogonal projection $P_h^k$ onto piecewise $\mathcal{P}_k$:

$$
\operatorname{div}(\Pi_h^{\mathrm{RT}} \mathbf{q}) = P_h^k (\operatorname{div} \mathbf{q}) \qquad \text{for all } \mathbf{q} \in H^1(\Omega)^d.
$$

## Depends on

- [Ciarlet finite element triple and unisolvence](../lagrange-elements-and-bramble-hilbert/ciarlet-finite-element-and-unisolvence.md)
- [Hilbert spaces H(div; Ω) and H(curl; Ω)](h-div-and-h-curl-spaces.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](../lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md)

## Proof depends on

- [Ciarlet finite element triple and unisolvence](../lagrange-elements-and-bramble-hilbert/ciarlet-finite-element-and-unisolvence.md)
- [Hilbert spaces H(div; Ω) and H(curl; Ω)](h-div-and-h-curl-spaces.md)
- [Sobolev trace inequality on bounded Lipschitz domains and simplex faces](../lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md)

## Sources

- [P.-A. Raviart and J. M. Thomas, A mixed finite element method for 2-nd order elliptic problems, *Lecture Notes in Math.* 606, Springer, 1977, pp. 292–315](https://doi.org/10.1007/BFb0064470), Section 3, Theorem 3, pp. 299–303.
- [D. Boffi, F. Brezzi, and M. Fortin, *Mixed Finite Element Methods and Applications*, Springer, 2013](https://doi.org/10.1007/978-3-642-36519-5), Section 2.3.1, Proposition 2.3.4 and Section 2.5.2, pp. 62–65, 89–93.
