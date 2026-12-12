# Is Separated of grp Obj of is Closed Immersion

A group scheme over a scheme `S` (`f : G ⟶ S` with a group object structure on `Over.mk f`)
whose identity section `S ⟶ G` is a closed immersion is separated over `S`: the diagonal of `G`
is the base change of the identity section along the division map
(`CategoryTheory.GrpObj.isPullback_lift_id_id`).

This is the "if" direction, for separatedness, of the Stacks project, Groupoid Schemes,
Lemma 39.6.1 (Tag 047G): "Let `S` be a scheme. Let `G` be a group scheme over `S`. Then `G → S` is
separated (resp. quasi-separated) if and only if the identity morphism `e : S → G` is a closed
immersion (resp. quasi-compact)."
