# Witt V-pro-complexes

Fix a prime p and a topos T. Interpret all the following algebras and maps internally in T (ordinary rings give the special case T=Sets). A V-pro-complex consists of strict nonnegative DG Z-algebras M_n, with M_n=0 for n≤0, restriction maps R:M_(n+1)→M_n that are DG-algebra morphisms, and additive degree-preserving maps V:M_n^i→M_(n+1)^i satisfying RV=VR. Let A=M_1^0 be an F_p-algebra. For n≥1 identify M_n^0=W_n(A), with the standard Witt restriction and Verschiebung on degree0. Require V(x d(y))=V(x)d(V(y)) for homogeneous x,y in M_n, and (V(y))d[a]=V([a]^(p−1)y)d(V[a]) for a in A and y in M_n^0=W_n(A). Here[a] is the Teichmuller lift. Morphisms are compatible DG-algebra maps f_n, with f_n^0=W_n(f_1^0), commuting with R and V. Their category is VDR.

## Construction

Package the exact data and equations of Illusie I.Definition1.1. Restriction commutes with the differential; Verschiebung is only asserted to be additive and graded, not a chain map. The second product relation has degree-zero y, exactly as in the primary source. Composition of compatible DG maps defines the category and the functor VDR→F_p-algebras, M↦M_1^0.

## Depends on

- [Strict nonnegative differential graded algebras](../../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/differential-graded-algebras/strict-nonnegative-differential-graded-algebra.md)
- [The p-typical Witt coefficient type](../../../../../RingTheory/ideals-and-constructions/witt-vectors/coefficients-and-truncation/p-typical-witt-vector.md)
- [The finite-length Witt coefficient type](../../../../../RingTheory/ideals-and-constructions/witt-vectors/coefficients-and-truncation/truncated-witt-vector.md)
- [The finite-length Witt-vector ring structure](../../../../../RingTheory/ideals-and-constructions/witt-vectors/coefficients-and-truncation/truncated-witt-commutative-ring.md)
- [The finite-length Teichmuller lift](../../../../../RingTheory/ideals-and-constructions/witt-vectors/finite-witt-teichmuller-lift.md)
- [Restriction between finite-length Witt rings](../../../../../RingTheory/ideals-and-constructions/witt-vectors/coefficients-and-truncation/finite-witt-restriction-ring-homomorphism.md)
- [The finite-length Witt homomorphism induced by a ring map](../../../../../RingTheory/ideals-and-constructions/witt-vectors/finite-witt-ring-homomorphism.md)
- [Verschiebung between finite-length Witt groups](../../../../../RingTheory/ideals-and-constructions/witt-vectors/finite-witt-verschiebung.md)

## Proof depends on

- [Restriction commutes with finite Witt Verschiebung](../../../../../RingTheory/ideals-and-constructions/witt-vectors/finite-witt-restriction-verschiebung.md)

## Sources

- Illusie, “Complexe de de Rham-Witt et cohomologie cristalline,” Annales scientifiques de l’É.N.S. 12 (1979), 501–661 — [source edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), Preliminary chapter 0 § 3.1.1, p. 534; chapter I Definition 1.1 and forgetful functor 1.2, p. 543.
