# The actual cyclic E-cochain Gysin computation

Fix a perfect field k of characteristic p, a one-dimensional formal group of finite height n>0 over k, and its commutative Morava E-theory realization with E0=W(k)[[u1,...,u_(n-1)]]. Use the normalized complex orientation with lambda the dual tautological line and a chosen periodicity class. The oriented lambda^p cofiber yields E^0BC_p isomorphic to E0[[x]]/([p]_F(x)) and E^oddBC_p=0; this ring has constant coefficient action and is finite free of rank p^n over E0. The coefficient ring is complete Noetherian local, p acts injectively, and the residue p-series has order p^n with an invertible leading coefficient.

## Proof sketch

Apply cohomology to the disk/sphere cofiber and identify the Thom term by the specialized line-power isomorphism. Its map is multiplication by [p]_F(x), which is injective by its regular linear coefficient. The even long exact sequence gives the quotient; the odd group is its kernel and iszero. The distinguished-series quotient supplies the rank and basis. No assertion of general odd-input extended-power evenness or E-infinity realization of an arbitrary gradedring is used.

## Depends on

- [line power sphere bundle cyclic classifier](line-power-sphere-bundle-cyclic-classifier.md)
- [line power thom isomorphism](line-power-thom-isomorphism.md)
- [morava e infinity realization](../../morava-theory-constructions/spectral-realizations-and-actions/morava-e-infinity-realization.md)
- [lubin tate deformation representability](../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)

## Proof depends on

- [even periodic cp infinity cohomology](even-periodic-cp-infinity-cohomology.md)
- [regular leading coefficient power series](regular-leading-coefficient-power-series.md)
- [p series distinguished coefficient quotient](p-series-distinguished-coefficient-quotient.md)

## Sources

- C.Rezk, The congruence criterion for power operations in MoravaE-theory, HHA11(2)(2009)327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Lemma3.11,c=0 calculation,pp337–338 (arXivv2Lemma3.19).
