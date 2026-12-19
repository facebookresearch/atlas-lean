# Dimension vectors under reflection

Let $V$ be a finite-dimensional representation of a finite quiver $Q$ over a field. At a sink or source $i$, write $s_i$ for the simple reflection on vertex coordinates: it fixes the coordinates other than $i$ and replaces $x_i$ by $-x_i+\sum_{h}x_{j(h)}$, where $h$ ranges over arrows incident to $i$ and $j(h)$ is the other endpoint. Write $d(V)$ for the dimension vector.

- At a sink $i$, if the incoming maps jointly surject onto $V_i$, then $d(F_i^+V)=s_i(d(V))$.
- At a source $i$, if the map from $V_i$ with the outgoing maps as components is injective, then $d(F_i^-V)=s_i(d(V))$.

## Depends on

- [Finite Quiver](../../../AlgebraicGeometry/group-schemes/torsors-and-quotients/quiver-git/finite-quiver.md)
- [Representations](../../../CategoryTheory/triangulated-categories/derived-quiver-stability/representations.md)
- [Dimension Vector](../../../CategoryTheory/triangulated-categories/derived-quiver-stability/dimension-vector.md)
- [Reflection attached to a vector and a linear form](../../../LinearAlgebra/linear-maps-and-duality/linear-reflections/reflections/reflection.md)
- [Reflection at a sink](sink-reflection.md)
- [Reflection at a source](source-reflection.md)

## Sources

- P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy, §6.6, Proposition 6.6.8 and the coordinate calculation in its proof, pp. 172–173; §6.4, Definition 6.4.10, p. 167 (simple reflections). (not read; unverified)
- H. Krause, [*Representations of quivers via reflection functors*](https://arxiv.org/pdf/0804.1428v2), Bielefeld course notes, arXiv:0804.1428v2, §3.3, Lemma 3.3.2(3)–(4), p. 10; the base field is arbitrary (§1, p. 1).
