# Group schemes over a field are separated

Let `k` be a ring whose spectrum `Spec k` has at
most one point (for example a field, or a local ring of dimension zero) and `G` a group scheme over
`k` (`f : G ⟶ Spec k` with a group object structure on `Over.mk f`). Then `f` is separated.

The case of a field `k` is the Stacks project, Groupoid Schemes, Lemma 39.7.3 (Tag 047L): "Let `G`
be a group scheme over a field. Then `G` is a separated scheme." The identity section is a section
of the structure morphism to the scheme `Spec k`, which has at most one point, hence a closed
immersion (`AlgebraicGeometry.isClosedImmersion_of_comp_eq_id`).
