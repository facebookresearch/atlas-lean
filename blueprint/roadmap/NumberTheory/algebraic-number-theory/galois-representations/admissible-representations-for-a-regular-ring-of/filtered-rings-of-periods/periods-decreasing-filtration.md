# `D_S(V)` as a filtered vector space

**`D_S(V)` as a filtered vector space** (Fontaine, *Représentations p-adiques semi-stables*,
Exposé III, §3.4 p. 140 and §3.7 p. 141, for `S = B_dR`): if `S^H` is a field, as it is for a
regular ring (`Representation.IsRegularPeriodRing.isField`), and `(Fil^i S)` is a decreasing,
separated and exhaustive filtration of `S` by `F`-subspaces stable under multiplication by `S^H`,
the subspaces `Fil^i D_S(V) = (Fil^i S ⊗_F V)^H` (`Representation.periodsFiltration`) form a
decreasing, separated and exhaustive filtration of the `S^H`-vector space `D_S(V)`, whatever the
dimension of `V`. Its graded pieces are `DecreasingFiltration.gr`.
