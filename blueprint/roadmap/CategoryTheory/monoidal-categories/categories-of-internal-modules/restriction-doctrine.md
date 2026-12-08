# Restriction Doctrine

For a braided Cartesian category `C`, the pseudofunctor from
`LocallyDiscrete (RingObjCat C)ᵒᵖ` to `Cat` with object assignment `R ↦ ModuleObjCat R.unop.X`
and 1-cell assignment `f ↦ (restrictScalars f.unop.hom).toCatHom`. Its identity and composition
comparisons use `restrictScalarsIdIso R.unop.X` and
`restrictScalarsCompIso g.unop.hom f.unop.hom`, with identity carrier components in both directions.
Its equality 2-cells are the induced equality transports.
