# Cover Preserving iff of coverage

For `F : C ⥤ D`, a coverage `J` on `C` and a Grothendieck topology `K` on `D`,
`CoverPreserving J.toGrothendieck K F` holds exactly when
`Sieve.generate (R.map F) ∈ K (F.obj X)` for every `X : C` and every generator `R ∈ J X`.
