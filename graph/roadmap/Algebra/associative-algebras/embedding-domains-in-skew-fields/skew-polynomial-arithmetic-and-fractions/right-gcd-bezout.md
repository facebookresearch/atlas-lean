# A monic greatest common right divisor has a left Bézout expression

Let $K$ be a field and $\sigma$ an automorphism of $K$. In $A=K[X;\sigma]$ the coefficients are on the left and $Xa=\sigma(a)X$ for $a\in K$.

For $f,g\in A$ not both zero, there is a unique monic $d\in A$ dividing $f$ and $g$ on the right such that every common right divisor of $f$ and $g$ divides $d$ on the right. Here monic means nonzero with leading coefficient one, and $h$ divides $a$ on the right if $a=wh$ for some $w\in A$.

There exist $u,v\in A$ with

$$
d=uf+vg.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Monic greatest common right divisor of skew polynomials](monic-common-right-divisor.md)

## Proof depends on

- [Remainders and left coefficient rows in extended right division](extended-right-division.md)
- [The coefficient rows track the two current remainders](left-row-tracking.md)
- [The last nonzero right remainder generates the sum of the left ideals](last-right-remainder.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)

## Sources

- H. Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), Chapter 8 of [*Concise Encyclopedia of Coding Theory*](https://www.routledge.com/link/link/p/book/9781138551992), Chapman & Hall/CRC (2021). Locations in arXiv:1902.03516v2 (4 March 2019), §2: Definition 2.6, p. 4, and Theorem 2.8(b), p. 5, for existence, uniqueness and the Bézout identity.
- J. Gómez-Torrecillas, [*Basic Module Theory over Non-commutative Rings with Computational Aspects of Operator Algebras*](https://doi.org/10.1007/978-3-642-54479-8_2), Springer (2014), pp. 23–82. Locations in [arXiv:1312.7096v1](https://arxiv.org/pdf/1312.7096v1): §2.1.2, p. 14, for uniqueness of a generator up to a nonzero constant on the left.
