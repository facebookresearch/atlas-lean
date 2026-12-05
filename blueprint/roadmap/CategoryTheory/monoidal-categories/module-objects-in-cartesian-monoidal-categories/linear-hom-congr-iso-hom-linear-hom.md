# Linear Hom Congr Iso hom linear Homι

The forward comparison for `e : M ≅ M'` and `d : N ≅ N'` satisfies the ambient inclusion
equation:
`(linearHomCongrIso e d).hom ≫ linearHomι M' N' = linearHomι M N ≫ (MonoidalClosed.pre
e.inv.hom).app N.X ≫ (ihom M'.X).map d.hom.hom`.
