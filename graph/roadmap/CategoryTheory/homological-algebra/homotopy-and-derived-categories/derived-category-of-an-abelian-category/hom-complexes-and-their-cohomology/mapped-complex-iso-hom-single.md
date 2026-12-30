# Mapped Complex Iso Hom Single

Let C be preadditive with a zero object, Z an object and K an integer cochain complex. Write
F_Z=Hom_C(Z,−) and H_Z(K)=HomComplex(Z[0],K). The cochain-complex isomorphism e_K : F_Z(K) ≅ H_Z(K)
is `Hom.isoOfComponents` with degree-n component
`(Cochain.fromSingleEquiv (zero_add n)).symm.toAddCommGrpIso`.
Thus its component sends f : Z → K^n to `Cochain.fromSingleMk f (zero_add n)`;
the differential compatibility is the native `δ_fromSingleMk` identity.
