# Linear Hom Congr Iso inv linear Homι

The inverse comparison for `e : M ≅ M'` and `d : N ≅ N'` satisfies the ambient inclusion
equation:
`(linearHomCongrIso e d).inv ≫ linearHomι M N = linearHomι M' N' ≫ (ihom M'.X).map d.inv.hom
≫ (MonoidalClosed.pre e.hom.hom).app N.X`.
