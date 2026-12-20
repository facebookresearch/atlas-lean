# Group schemes over a field are separated

Let `k` be a field and `G` a group scheme over
`k` (`f : G ⟶ Spec k` with a group object structure on `Over.mk f`). Then `f` is separated.

This is the Stacks project, Groupoid Schemes, Lemma 39.7.3 (Tag 047L): "Let `G` be a group scheme
over a field. Then `G` is a separated scheme." Its identity section is a section of the structure
morphism to the one-point scheme `Spec k`, hence a closed immersion
(`AlgebraicGeometry.isClosedImmersion_of_comp_eq_id`).
