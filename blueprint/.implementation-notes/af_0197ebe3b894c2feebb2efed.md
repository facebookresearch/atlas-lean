# Implementation scope

This is the full source-derived theorem of the article. Existing native interfaces are reused with their complete scalar, universe, coefficient and tensor conditions. No new project Lean declaration or formalization credit is assigned.

Exact existing library reuse:

```json
{
  "declaration": "HomologicalComplex.homCochainComplexFunctor_map_quasiIso_of_projective",
  "canonical_ID": "af_1db0ff2e22d0dcf68aaef75f",
  "full_hypotheses": "Abelian category C; nonnegative K,L; every term of both complexes projective; actual given f a quasi-isomorphism; arbitrary coefficient G"
}
```

For a simplex universe contained in $U$, use $R_U=\mathrm{ULift}^{U}\mathbb Q$ with the transported field structure. Form the free simplex modules, diagonals, coefficient multiplication, linear Hom and graded pairing in the common universe over $R_U$. Transport function values along $R_U\simeq\mathbb Q$, which commutes with finite signed boundary sums, multiplication, unit and pullback. The inverse is pointwise lift. Keep the coefficient binder at the actual morphism universe.
