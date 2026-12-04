# A number-ring Mennicke image has exponent dividing the root count

For $A=\mathcal O_F$ and a Mennicke symbol on $W_A(A)$, every image element has order dividing $M=|\mu(F)|$.

## Proof sketch

For each prime $p$, use the two-prime representative. The residue-unit homomorphism with $d=1$ puts its value in the image of $(A/a_1A)^\times$. Comaximality and the Chinese remainder theorem identify this with the two finite residue-unit groups. Their product has exponent dividing $\operatorname{lcm}(N(P_1)-1,N(P_2)-1)$, whose $p$-valuation is at most $v_p(M)$. One such finite residue image already makes the value finite-order; applying the bound for every prime gives order dividing $M$. The product's cardinality is not the asserted bound.

## Depends on

- [Mennicke symbol](../../mennicke-symbol.md)

## Proof depends on

- [A unit-ideal pair has a two-prime arithmetic representative](two-prime-unit-ideal-row-reduction.md)
- [Residue units give a Mennicke homomorphism](../../residue-unit-mennicke-homomorphism.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../../ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)
- [Distinct maximal ideals are comaximal](../../../../commutative-rings/maximal-ideals-and-quotients/distinct-maximal-ideals-are-comaximal.md)
- [A comaximal ideal product is its intersection](coprime-ideal-product-intersection.md)
- [Units of a finite group with zero have one fewer element](../field-and-norm-inputs/finite-group-with-zero-unit-cardinality.md)
- [The integer powers of a group element that equal the identity are the multiples of its order](../../../../../GroupTheory/orders-and-spectra/element-order-divides-exponent.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS33(1967),59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), Theorem3.2 and Lemmas2.7–2.9, printed pp.67–68,72–73; exact product EXPONENT/lcm argument.
