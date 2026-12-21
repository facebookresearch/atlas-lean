# Is Cocontinuous iff of coverage

For `F : C ⥤ D`, a Grothendieck topology `J` on `C` and a coverage `K` on `D`,
`F.IsCocontinuous J K.toGrothendieck` holds exactly when
`(Sieve.generate R).functorPullback F ∈ J X` for every `X : C` and every generator
`R ∈ K (F.obj X)`.
