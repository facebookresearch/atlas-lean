# Mapping from a finite complex commutes with highly connected realization

For a based finite CW complex W of dimension d and a simplicial pointed homotopy type X• whose levels are d-connective, meaning π_i=0 for i<d with the usual nonempty connectivity convention, the natural |Map_*(W,X•)|→Map_*(W,|X•|) is an equivalence. For d≥1 this means the levels are classically (d−1)-connected.

## Proof sketch

Induct on the cells of W. It holds for S^0 and finite wedges because realization preserves products. An n-cell attachment gives a homotopy pullback of mapping spaces over maps from the attaching (n−1)-spheres. That base is levelwise connected by the dimension/connectivity bound, so the connected-base homotopy-realization lemma preserves the pullback and completes the induction.

## Depends on

- [CW complexes](../../cw-complex.md)
- [Connectedness of a space in degree n](../../higher-homotopy-groups/n-connected-space.md)

## Proof depends on

- [Homotopy realization over connected base levels](../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/classical-space-models/topological-realization/connected-base-homotopy-realization-pullback.md)

## Sources

- Rosona Eldred, Gijs Heuts, Akhil Mathew and Lennart Meier, Monadicity of the Bousfield–Kuhn functor, Proceedings of the American Mathematical Society 147 (2019), DOI 10.1090/proc/14331 — [source edition](https://arxiv.org/pdf/1707.05986), Proposition 4.2 and proof using Lemma 4.3, pp. 6–7.
