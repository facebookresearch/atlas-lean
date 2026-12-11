# Chinese remainder coordinates of the Berlekamp subalgebra

Over a field $F$ of $q$ elements, let $f=f_1\cdots f_r$ be monic, square-free and of positive degree, with the $f_i$ distinct monic irreducibles. Set $E_i=F[X]/(f_i)$ and let $\theta:F[X]/(f)\to\prod_{i=1}^r E_i$ be reduction modulo the $f_i$. Then

$$
\theta(B_f)=\prod_{i=1}^r F\ \subseteq\ \prod_{i=1}^r E_i,
$$

where the $i$th copy of $F$ consists of the scalar elements of $E_i$. Each coordinate may be a different scalar; the image need not consist of diagonal tuples.

## Depends on

- [The Berlekamp subalgebra](fixed-subalgebra.md)
- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/quotient-ring.md)
- [Field](../../../Algebra/rings-and-fields/field.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Proof depends on

- [The cardinal-power endomorphism of a finite-field algebra](frobenius-over-the-base-field.md)
- [The Berlekamp subalgebra](fixed-subalgebra.md)
- [Chinese remainder theorem as an algebra isomorphism](../../../RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/quotient-inf-alg-equiv-pi-quotient.md)

## Expansion

The argument on p. 539 uses the fixed elements of the cardinal-power automorphism separately in each quotient field. See [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](https://github.com/facebookresearch/atlas-lean/blob/c18cb45396115c525de76feb810243cbc235d8e4/graph/roadmap/FieldTheory/finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md). A full proof still needs the coordinate comparison of that automorphism with the quotient-algebra endomorphism.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (16 June 2008), §20.5, pp. 538–539, the Chinese remainder description; Theorems 16.19 (p. 436) and 19.8 (p. 512).
