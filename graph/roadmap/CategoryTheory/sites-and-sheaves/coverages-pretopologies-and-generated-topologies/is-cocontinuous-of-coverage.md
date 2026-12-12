# Is Cocontinuous of coverage

Let `F : C ⥤ D`, let `J` be a Grothendieck topology on `C` and `K` a coverage on `D`.
If `(Sieve.generate R).functorPullback F ∈ J X` for every `X : C` and every generator
`R ∈ K (F.obj X)`, then `F.IsCocontinuous J K.toGrothendieck`. Only generators at objects
`F.obj X` are tested; no pullbacks are assumed.
