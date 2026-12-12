# Locally Constant Presheaf

The presheaf `U ↦ LocallyConstant U M` of locally constant `M`-valued functions on the small
étale site of `X`, with restriction by composition. Unlike
`AlgebraicGeometry.Scheme.locallyConstantPresheaf` in `ConstantGroupScheme`, a presheaf of groups on
the category of all `X`-schemes (with no topology, for a multiplicative group), it lives on the
small étale site and takes any type `M`; on objects, when `M` is a group, it is that presheaf
composed with `Etale.forget X` and the forgetful functor.
