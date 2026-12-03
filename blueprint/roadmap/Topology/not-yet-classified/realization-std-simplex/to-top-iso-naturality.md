# To Top Iso naturality

For `n, m : SimplexCategory` and `f : n ⟶ m`, the canonical realization isomorphisms
commute with the native barycentric-coordinate maps:
`SSet.toTop.map (stdSimplex.map f) ≫ (toTopIso m).hom =
  (toTopIso n).hom ≫ SimplexCategory.toTop₀.map f`.
Both sides map the realization of `stdSimplex.obj n` to the real standard simplex on
`Fin (m.len + 1)`.
