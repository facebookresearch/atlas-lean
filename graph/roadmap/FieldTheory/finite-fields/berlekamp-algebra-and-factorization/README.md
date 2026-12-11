# Berlekamp factorization over finite fields

In the quotient by a monic square-free polynomial, the elements fixed by Frobenius keep one base-field coordinate for each irreducible factor. The matrix step finds this fixed subalgebra without knowing the factors. A gcd can then separate them.

## The quotient and its fixed algebra

- [The cardinal-power endomorphism of a finite-field algebra](frobenius-over-the-base-field.md)
- [The Berlekamp subalgebra](fixed-subalgebra.md)
- [Chinese remainder coordinates of the Berlekamp subalgebra](chinese-remainder-coordinates.md)
- [A basis of the fixed algebra counts irreducible factors](dimension-counts-the-factors.md)

## Finding the fixed elements and splitting the modulus

- [The Berlekamp matrix and its row null space](frobenius-matrix.md)
- [A uniform Berlekamp element has independent scalar coordinates](uniform-residue-coordinates.md)
- [A gcd splits a square-free modulus using its fixed algebra](splitting-by-a-gcd.md)

## Related results

- [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](https://github.com/facebookresearch/atlas-lean/blob/c18cb45396115c525de76feb810243cbc235d8e4/graph/roadmap/FieldTheory/finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md)
- [The Frobenius power endomorphism](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/power-endomorphism.md)
- [Polynomial evaluation commutes with the Frobenius power](../aeval-pow-card-eq-pow-card.md)

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.5, pp. 538–542, Stages 1 and 2; §19.2, Theorems 19.7–19.8, p. 512.
