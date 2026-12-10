# Reflection at a source

Let $i$ be a source of a finite quiver $Q$ (no arrow ends at $i$), and let $V$ be a representation over a field $k$. Reverse all arrows incident to $i$ to form $Q_i$. On objects, the source reflection functor takes $V$ to the representation $F_i^-V$ of $Q_i$ constructed as follows. Take the map with the outgoing arrows as components:

$$
\psi:V_i\longrightarrow\bigoplus_{h:i\to j}V_j,\qquad v\longmapsto(V_h(v))_h.
$$

Replace $V_i$ by the quotient of this direct sum by $\operatorname{im}\psi$. On the reversed arrow corresponding to $h:i\to j$, embed $V_j$ as the $h$-summand and then apply the quotient map. Leave the remaining spaces and maps unchanged.

For a morphism $f:V\to W$, keep its components away from $i$. The component at $i$ is the map on the two quotients induced by the direct sum of the $f_j$ over outgoing arrows $h:i\to j$.

## Depends on

- [Finite Quiver](../../../AlgebraicGeometry/not-yet-classified/quiver-git/finite-quiver.md)
- [Representations](../../../CategoryTheory/not-yet-classified/derived-quiver-stability/representations.md)
- [Linear map](../../modules/linear-map.md)
- [Range of a linear map as a subspace of its target](../../modules/range-linear-map.md)
- [Quotient module](../../modules/quotient-module.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, authors’ book copy, §6.6, Definitions 6.6.1–6.6.2, p. 168, and Definition 6.6.4, p. 169.
- H. Krause, [*Representations of quivers via reflection functors*](https://arxiv.org/pdf/0804.1428v2), Bielefeld course notes, arXiv:0804.1428v2, §3.3(2), p. 9; the base field is arbitrary (§1, p. 1).
