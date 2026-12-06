# Linear Hom Congr Iso

For `e : M ≅ M'` and `d : N ≅ N'`, construct `linearHom M N ≅ linearHom M' N'`.
Its forward map is `precomp e.inv N ≫ postcomp d.hom`, and its inverse map is
`postcomp d.inv ≫ precomp e.hom N`.
