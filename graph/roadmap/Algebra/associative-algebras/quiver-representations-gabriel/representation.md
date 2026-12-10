# Representations of a finite quiver

Let $Q$ be a finite quiver with vertex set $I$ and arrow set $H$, where the arrow $h$ starts at $s(h)$ and ends at $t(h)$, and let $k$ be a field. A **representation** $V$ of $Q$ over $k$ assigns a $k$-vector space $V_i$ to each vertex $i$ and a $k$-linear map $V_h:V_{s(h)}\to V_{t(h)}$ to each arrow $h$; the spaces may have any dimension. A **morphism** $f:V\to W$ of representations is a family of linear maps $f_i:V_i\to W_i$, one for each vertex, with $W_h\circ f_{s(h)}=f_{t(h)}\circ V_h$ for every arrow $h$. It is an **isomorphism** if every $f_i$ is bijective.

## Depends on

- [Finite Quiver](../../../AlgebraicGeometry/not-yet-classified/quiver-git/finite-quiver.md)
- [Linear map](../../modules/linear-map.md)

## Sources

- H. Krause, [*Representations of quivers via reflection functors*](https://arxiv.org/pdf/0804.1428v2), Bielefeld course notes, arXiv:0804.1428v2, §1.2, p. 2, and §1.3, pp. 2–3 (isomorphisms); the base field is arbitrary (§1, p. 1).
- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, authors’ book copy, §2.8, Definitions 2.8.3 and 2.8.10, pp. 19 and 21.
