# Bar Change Map

A monad morphism induces the degreewise comparison of two-sided bars.

For `h : T ⟶ S`, a right `S`-module `R : C ⥤ D` and a left `S`-module `L : A ⥤ C`, the map
in degree `n` is the double whiskering of `monadPowHom h n`. Its component at `a` is
`R(h^n_{L(a)})`, from the bar of the restricted modules to the original bar.
