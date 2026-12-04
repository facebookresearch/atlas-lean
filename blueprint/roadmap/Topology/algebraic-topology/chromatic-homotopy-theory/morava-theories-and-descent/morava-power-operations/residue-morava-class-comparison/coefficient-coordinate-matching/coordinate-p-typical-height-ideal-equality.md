# Ordinary p-series coefficients generate the p-typical height ideals

With A,G,b_i as above, let F be a formal group law and explicitly choose the isomorphism \(g:F\to G\), with \(g(x)=a x+O(x^2)\) and a a unit. Put \(c_i=[x^{p^i}][p]_F(x)\). For every r≥1, \((p,c_1,\ldots,c_r)=(p,b_1,\ldots,b_r)\). More precisely, \(c_i\equiv a^{p^i-1}b_i\pmod{(p,b_1,\ldots,b_{i-1})}\). In particular this applies to the strict Cartier p-typification of any law over A. No equality c_i=b_i before taking the lower-height quotient is asserted.

## Proof sketch

Apply the previous first-height coefficient calculation in A/J_i, then conjugate its p-series with the reduced coordinate isomorphism. This gives the stated congruence. For i=1 the prior ideal is (p). Inductively, if the two prior ideals agree, adjoining c_i or b_i gives the same ideal because a^(p^i−1) is a unit. This proves all finite-height ideal equalities. Cartier gives the required strict coordinate over every Z_(p)-algebra by specialization of its integral universal formula; p-torsion is allowed.

## Depends on

- [formal group law](../../../../../../../RingTheory/formal-power-series/formal-group-law.md)
- [law iso](../../../../../../../RingTheory/formal-power-series/power-series-quotients-and-subrings/homomorphisms-and-isomorphisms-of-formal-group-l/law-iso.md)
- [ideal](../../../../../../../RingTheory/commutative-rings/ideal.md)

## Proof depends on

- [formal coordinate first surviving p coefficient](formal-coordinate-first-surviving-p-coefficient.md)
- [p typical first height coefficient](p-typical-first-height-coefficient.md)
- [cartier p typification](../../../../../complex-oriented-cohomology/formal-groups-and-orientations/p-typical-formal-groups/cartier-p-typification.md)

## Sources

- D. C. Ravenel, Complex Cobordism and Stable Homotopy Groups of Spheres, 2nd ed., AMS Chelsea, 2004. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), Theorem A2.1.18 and its integral specialization, printed pp. 348–349; Theorem A2.2.3 and equation A2.2.4, printed pp. 354–355. The ideal equalities are the explicit coefficient/conjugation induction given here.
