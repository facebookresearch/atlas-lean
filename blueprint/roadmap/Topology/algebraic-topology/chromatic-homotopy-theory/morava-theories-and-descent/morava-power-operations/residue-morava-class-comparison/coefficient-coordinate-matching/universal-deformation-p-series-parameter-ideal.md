# The lower p-series coefficients generate the universal deformation maximal ideal

Let k be any perfect field of characteristic p, let Γ have finite height n≥1, and let F be its universal marked deformation over the complete local ring R. Write \(c_i=[x^{p^i}][p]_F(x)\). Then the maximal ideal is \(\mathfrak m=(p,c_1,\ldots,c_{n-1})\), and c_n is a unit. This is independent of the chosen coordinate on the universal deformation.

## Proof sketch

Use Rezk\'s actual universal chart from §5.10: R≅W(k)[[u_1,…,u_(n−1)]] and R/p≅k[[u_1,…,u_(n−1)]]. After the residue coordinate change of Lemma5.6, his cocycle construction and Lemma6.10 give a matrix of linear terms of the reduced c_1,…,c_(n−1) that is upper triangular with diagonal entries one. The augmentation-ideal criterion shows that those reduced coefficients generate (u_1,…,u_(n−1)). Lifting this equality across R→R/p gives m=(p,c_1,…,c_(n−1)). Lemma6.10 also gives c_n≡b modm, with b the nonzero height-n coefficient of Γ, so c_n is a unit. For another universal representative or coordinate, compare to this actual chart by the universal marked-deformation isomorphism. Apply Cartier to the chosen chart and the coordinate-height ideal equality to both representatives; their lower coefficient ideals agree. The residue leading-coefficient formula changes c_n by a unit, preserving its invertibility. The identification R/p with the residue power-series model is an actual part of this constructed chart, not inferred merely from the abstract residue-field equality R/m=k.

## Depends on

- [lubin tate deformation representability](../../../../../../../RingTheory/formal-power-series/lubin-tate-deformation-representability.md)
- [formal group law](../../../../../../../RingTheory/formal-power-series/formal-group-law.md)
- [ideal](../../../../../../../RingTheory/commutative-rings/ideal.md)

## Proof depends on

- [invertible linear terms generate augmentation ideal](invertible-linear-terms-generate-augmentation-ideal.md)
- [coordinate p typical height ideal equality](coordinate-p-typical-height-ideal-equality.md)
- [universal deformation mod p power series model](universal-deformation-mod-p-power-series-model.md)

## Sources

- C. Rezk, Notes on the Hopkins–Miller theorem, Contemporary Mathematics 220 (1998), 313–366. — [checked source](https://doi.org/10.1090/conm/220/03107), General perfect-field category, printed p. 314; Lemmas 5.6–5.7, printed pp. 321–322; universal deformation construction §5.10, printed p. 323; full §6.9 proof and Lemma 6.10, printed pp. 326–327. The displayed Jacobian acts on formal power-series rings, not polynomial rings.
- D. C. Ravenel, Complex Cobordism and Stable Homotopy Groups of Spheres, 2nd ed., AMS Chelsea, 2004. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), Theorem A2.1.18, printed pp. 348–349, for the coordinate comparison used to make the coefficient-ideal conclusion intrinsic.
