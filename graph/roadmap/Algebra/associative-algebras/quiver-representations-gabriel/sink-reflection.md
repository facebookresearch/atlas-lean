# Reflection at a sink

Let $i$ be a sink of a finite quiver $Q$ (no arrow starts at $i$), and let $V$ be a representation over an algebraically closed field $k$. Reverse all arrows incident to $i$ to form $Q_i$. On objects, the sink reflection functor takes $V$ to the representation $F_i^+V$ of $Q_i$ constructed as follows. Combine the incoming arrow maps into a single linear map

$$
\phi:\bigoplus_{h:j\to i} V_j\longrightarrow V_i,\qquad (v_h)_h\longmapsto\sum_{h:j\to i}V_h(v_h).
$$

Put $\ker\phi$ at $i$ and keep the other vertex spaces. For the reversal of $h:j\to i$, the new map takes a tuple in $\ker\phi$ to its $h$-coordinate in $V_j$. Arrows not incident to $i$ retain their maps.

## Depends on

- [Finite Quiver](../../../AlgebraicGeometry/not-yet-classified/quiver-git/finite-quiver.md)
- [Representations](../../../CategoryTheory/not-yet-classified/derived-quiver-stability/representations.md)
- [Linear map](../../modules/linear-map.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, authors’ book copy, §6.6, Definitions 6.6.1–6.6.3, pp. 168–169; compare the coordinate projection in the same definition in [arXiv:0901.0827v5](https://arxiv.org/pdf/0901.0827v5), §5.6, Definition 5.26, p. 90. For the default ground field, see §2.2, p. 8.
