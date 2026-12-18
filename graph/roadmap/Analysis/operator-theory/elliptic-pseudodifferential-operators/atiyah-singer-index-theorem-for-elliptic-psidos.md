# Atiyah–Singer index theorem for elliptic pseudodifferential operators

For every elliptic classical pseudodifferential operator $P \in \Psi^m_{\mathrm{cl}}(M; E, F)$ on a closed smooth $n$-dimensional manifold $M$, the Atiyah–Singer index theorem equates its analytic Fredholm index $\operatorname{ind}(P)$ to the topological index of its principal symbol class in compactly supported $K$-theory $K(T^*M)$.

Let $[\sigma_m(P)] \in K(T^*M)$ be the difference bundle class determined by the principal symbol isomorphism $\sigma_m(P)$ between $\pi^*E$ and $\pi^*F$ over $T^*M \setminus 0$.

**Theorem (Atiyah–Singer).** The analytic index of $P$ equals the topological index $\operatorname{ind}_t([\sigma_m(P)])$ constructed via embedding $M \hookrightarrow \mathbb{R}^N$ and Bott periodicity, and in rational cohomology is given by the cohomological formula

$$
\operatorname{ind}(P) = (-1)^n \int_{T^*M} \operatorname{ch}([\sigma_m(P)]) \wedge \pi^* \operatorname{Td}(TM \otimes \mathbb{C}),
$$

where $\operatorname{ch}$ is the Chern character from $K(T^*M)$ to $H_c^{\mathrm{even}}(T^*M; \mathbb{Q})$, $\operatorname{Td}(TM \otimes \mathbb{C})$ is the Todd class of the complexified tangent bundle, and $T^*M$ (identified with $TM$ via a Riemannian metric) carries its canonical almost-complex orientation as in Atiyah–Singer III (Theorem 2.12).

## Expansion

A good expansion contains:

1. **Compactly supported $K$-theory of $T^*M$:** difference-bundle construction $[\sigma_m(P)] \in K(T^*M)$, excision, and multiplicativity.
2. **Thom isomorphism and topological pushforward:** $K$-theoretic Thom isomorphism for complex vector bundles, Bott periodicity, and the Gysin pushforward $i_! \colon K(T^*M) \to K(T^*\mathbb{R}^N) \cong \mathbb{Z}$ defining $\operatorname{ind}_t$.
3. **Axiomatic uniqueness or heat-kernel proof:** verification of normalization, excision, multiplicativity, and homotopy invariance of $\operatorname{ind}$ on $K(T^*M)$ (Atiyah–Singer I/III), or the local index density via Getzler rescaling and the Chern–Weil formula for $\operatorname{ch}$ and $\operatorname{Td}$.

## Depends on

- [Fredholm property and index stability of elliptic pseudodifferential operators](fredholm-property-and-index-of-elliptic-psidos.md)

## Proof depends on

- [Fredholm property and index stability of elliptic pseudodifferential operators](fredholm-property-and-index-of-elliptic-psidos.md)

## Sources

- Michael F. Atiyah and Isadore M. Singer, "The Index of Elliptic Operators: I", *Annals of Mathematics* **87** (1968), 484–530, [DOI: 10.2307/1970715](https://doi.org/10.2307/1970715).
- Michael F. Atiyah and Isadore M. Singer, "The Index of Elliptic Operators: III", *Annals of Mathematics* **87** (1968), 546–604, [DOI: 10.2307/1970717](https://doi.org/10.2307/1970717).
- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 19.3, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
