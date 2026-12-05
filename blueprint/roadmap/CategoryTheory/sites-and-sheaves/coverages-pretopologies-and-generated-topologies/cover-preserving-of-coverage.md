# Cover Preserving of coverage

Let `F : C ⥤ D`, let `J` be a coverage on `C` and `K` a Grothendieck topology on `D`.
If `Sieve.generate (R.map F) ∈ K (F.obj X)` for every `X : C` and every generator `R ∈ J X`,
then `CoverPreserving J.toGrothendieck K F`. No pullbacks are assumed.
