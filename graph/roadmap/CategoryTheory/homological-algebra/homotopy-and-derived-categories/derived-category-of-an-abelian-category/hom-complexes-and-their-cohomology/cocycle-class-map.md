# Cocycle Class Map

Let C be preadditive, K,L integer cochain complexes and q ∈ ℤ. For
`h = leftHomologyData K L q`, the additive cocycle-class map is the composite
`h.π ≫ h.homologyIso.inv`. On a cocycle z it has value `h.homologyIso.inv (h.π z)`.
Equivalently, it is `CohomologyClass.mk z` transported by `(homologyAddEquiv K L q).symm`
to the native homology object.
