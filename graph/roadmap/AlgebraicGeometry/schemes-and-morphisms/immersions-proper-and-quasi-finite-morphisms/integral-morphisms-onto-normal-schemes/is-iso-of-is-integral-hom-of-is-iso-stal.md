# Is Iso of is Integral Hom of is Iso stalk Map

Let `g : Y ⟶ N` be an integral morphism of integral schemes such that the stalk map of `g` at
the generic point of `Y` is an isomorphism. If `N` is normal, in the form that `Γ(N, U)` is
integrally closed for every nonempty affine open `U` of `N`, then `g` is an isomorphism.
Stalkwise normality implies this affine form for integral schemes, by
`isIntegrallyClosed_of_isIntegrallyClosed_stalk`. It is not assumed that `g` maps the generic
point of `Y` to the generic point of `N`: this follows from the stalk map being an isomorphism,
since the stalk of `N` at the image point is then a field. The statement for integral birational
morphisms (Stacks, Tag 0AB1), which do map the generic point to the generic point and induce an
isomorphism of function fields, is the special case.
