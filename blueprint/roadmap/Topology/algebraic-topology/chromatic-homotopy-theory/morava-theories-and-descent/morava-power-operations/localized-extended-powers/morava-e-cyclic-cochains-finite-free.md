# Cyclic Morava E-cochains are finite free

For the constant coefficient action, $C^*(BC_p;E)$ is a finite-free $E$-module of rank $p^n$, concentrated in even homotopy. With an orientation coordinate $x$,

$$
E^0BC_p\cong E_0[[x]]/([p]_F(x)).
$$


The quotient has basis $1,x,\ldots,x^{p^n-1}$ over $E_0$.

## Proof sketch

Use the actual projective-infinity and dual-tautological line-power Thom/cofiber model to obtain the Gysin sequence, with the canonical complex orientation and its matching fiber normalization. The opposite tautological convention changes the coordinate by the formal inverse [-1]_F. The p-series has regular linear coefficient p; its residue order is p^n with a unit leading coefficient, without a coordinate normalization assumption. The quotient is finite free by the named distinguished-series coefficient theorem. Lift its basis to E-module maps from E and assemble the finite wedge equivalence as in the finite-free Hom comparison. This retains the ordinary cochain function module and constant coefficient action.

## Depends on

- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)
- [Complex orientation](../../../../complex-oriented-cohomology/complex-orientation.md)

## Proof depends on

- [Thom isomorphism for complex bundles](../../../../complex-oriented-cohomology/thom-isomorphism.md)
- [The distinguished p-series coefficient quotient](../cyclic-cochain-proof/p-series-distinguished-coefficient-quotient.md)
- [The actual cyclic E-cochain Gysin computation](../cyclic-cochain-proof/cyclic-cochain-gysin-computation.md)

## Expansion

Complete the actual rank-one Thom-cell/classifier, universal dual-line orientation transport, Witt/Lubin–Tate p-regularity, and complete-Noetherian Weierstrass preparation/division models in the named prerequisites. The broader Thom/MU and all-complete-base subgroup claims are not substituted for those inputs.

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Lemma 3.11, pp. 337–338, c=0 case (arXiv v2 Lemma3.19); CMNN2024 Lemma4.2 supplies the same cochain formula..
