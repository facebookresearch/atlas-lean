# Nédélec H(curl)-conforming edge element of the first kind

The Nédélec edge element of the first kind in three dimensions is unisolvent under tangential edge, face, and interior moments and assembles into an $H(\operatorname{curl})$-conforming finite-element space satisfying $\operatorname{curl}(\mathcal{N}_k(\mathcal{T}_h)) \subseteq \mathrm{RT}_{k-1}(\mathcal{T}_h)$.

Let $k \ge 1$ be an integer and let $T \subset \mathbb{R}^3$ be a nondegenerate tetrahedron. Define the first-kind Nédélec polynomial space

$$
\mathcal{N}_k(T) = [\mathcal{P}_{k-1}(T)]^3 \oplus S_k(T), \qquad S_k(T) = \bigl\{ \mathbf{p} \in [\tilde{\mathcal{P}}_k(T)]^3 : \mathbf{x} \cdot \mathbf{p}(\mathbf{x}) = 0 \bigr\},
$$

where $\tilde{\mathcal{P}}_k(T)$ denotes homogeneous polynomials of degree $k$, giving $\dim \mathcal{N}_k(T) = \frac{1}{2} k(k + 2)(k + 3)$ (in particular, $\dim \mathcal{N}_1(T) = 6$, one tangential degree of freedom per edge). Define the degrees of freedom $\Sigma_k^{\mathcal{N}}(T)$ by:

1. edge tangential moments $\int_e (\mathbf{u} \cdot \mathbf{t}_e) q\,ds$ for each edge $e$ and each $q$ in a fixed basis of $\mathcal{P}_{k-1}(e)$;
2. face tangential moments $\int_F (\mathbf{u} \times \mathbf{n}_F) \cdot \mathbf{q}\,dA$ for each face $F$ and each $\mathbf{q}$ in a fixed basis of $[\mathcal{P}_{k-2}(F)]^2$ (for $k \ge 2$);
3. interior moments $\int_T \mathbf{u} \cdot \mathbf{q}\,dx$ for each $\mathbf{q}$ in a fixed basis of $[\mathcal{P}_{k-3}(T)]^3$ (for $k \ge 3$).

Matching these moments is the same as matching the moments against every test polynomial in those spaces.

Then $(T, \mathcal{N}_k(T), \Sigma_k^{\mathcal{N}}(T))$ is unisolvent, tangential traces across faces are uniquely determined by face and edge degrees of freedom, the global space $\mathcal{N}_k(\mathcal{T}_h)$ is $H(\operatorname{curl}; \Omega)$-conforming, and $\operatorname{curl}(\mathcal{N}_k(\mathcal{T}_h)) \subseteq \mathrm{RT}_{k-1}(\mathcal{T}_h)$.

## Depends on

- [Ciarlet finite element triple and unisolvence](../lagrange-elements-and-bramble-hilbert/ciarlet-finite-element-and-unisolvence.md)
- [Hilbert spaces H(div; Ω) and H(curl; Ω)](h-div-and-h-curl-spaces.md)
- [Raviart–Thomas H(div)-conforming finite element and commuting diagram](raviart-thomas-h-div-finite-element.md)

## Proof depends on

- [Ciarlet finite element triple and unisolvence](../lagrange-elements-and-bramble-hilbert/ciarlet-finite-element-and-unisolvence.md)
- [Hilbert spaces H(div; Ω) and H(curl; Ω)](h-div-and-h-curl-spaces.md)

## Sources

- [J.-C. Nédélec, Mixed finite elements in $\mathbb{R}^3$, *Numer. Math.* 35 (1980), 315–341](https://doi.org/10.1007/BF01396415), Section 2, Theorems 1 and 2, pp. 319–324.
- [P. Monk, *Finite Element Methods for Maxwell's Equations*, Oxford Univ. Press, 2003](https://doi.org/10.1093/acprof:oso/9780198508885.001.0001), Chapter 5, Section 5.5, Lemma 5.29 and Theorem 5.31, pp. 122–125.
