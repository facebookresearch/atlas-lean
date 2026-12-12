# Over Post Pullback Iso

For `f : X ⟶ Y` and a functor preserving pullbacks over `Y`, the natural comparison is
`Over.pullback f ⋙ Over.post F ≅ Over.post F ⋙ Over.pullback (F.map f)` from `Over Y` to
`Over (F.obj X)`. It uses limit-chosen pullbacks along `f` and `F.map f`, with forward
component `pullbackComparison F E.hom f` on underlying objects at `E : Over Y`.
