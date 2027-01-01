# Hom Single Shift Iso

Let C be preadditive with a zero object, Z an object, K an integer cochain complex and a ∈ ℤ.
Write e_K : F_Z(K) ≅ HomComplex(Z[0],K) for `mappedComplexIsoHomSingle`, and let
σ_{a,K} : F_Z(K[a]) ≅ F_Z(K)[a] be the mapped-Coyoneda shift isomorphism.
The target-shift comparison is the composite
`shiftFunctor.mapIso e_K.symm ≪≫ σ_{a,K}.symm ≪≫ e_{K[a]}`,
from HomComplex(Z[0],K)[a] to HomComplex(Z[0],K[a]).
