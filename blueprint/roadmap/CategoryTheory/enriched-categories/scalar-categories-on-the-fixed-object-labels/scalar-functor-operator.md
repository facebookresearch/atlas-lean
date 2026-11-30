# Scalar Functor operator

The degreewise Hom maps of `F` commute with every scalar simplex operator `f : q ⟶ r`:

```lean
(homMap F x y).app r ((hom C x y).map f a) =
  (hom D x y).map f ((homMap F x y).app q a)
```
