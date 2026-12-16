# Internal Hom To Target Mod Obj

In a braided closed monoidal category with equalizers, the object `Hom_A(M, N)` of
`A`-linear maps over a commutative monoid `A` carries the target action
`(a • f)(m) = a • f(m)`. Its carrier is the existing `Mod.ihom`, and the action factors
through its inclusion into the ambient internal Hom.
