# Monic greatest common right divisor of skew polynomials

Let $K$ be a field and $\sigma$ an automorphism of $K$. In $A=K[X;\sigma]$ the coefficients are on the left and $Xa=\sigma(a)X$ for $a\in K$.

For $a,b\in A$, write $a\mid_r b$ if $b=wa$ for some $w\in A$. The degree of a nonzero polynomial is its largest exponent with nonzero coefficient, and its leading coefficient is the coefficient at that exponent. Put $\deg 0=-\infty$. A polynomial is monic if it is nonzero and its leading coefficient is one.

For $f,g\in A$ not both zero, a monic greatest common right divisor is a monic $d\in A$ with $d\mid_r f$, $d\mid_r g$ and

$$
\forall h\in A,\qquad h\mid_r f\ \text{and}\ h\mid_r g\ \Longrightarrow\ h\mid_r d.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)

## Sources

- H. Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), Chapter 8 of [*Concise Encyclopedia of Coding Theory*](https://www.routledge.com/link/link/p/book/9781138551992), Chapman & Hall/CRC (2021). Locations in arXiv:1902.03516v2 (4 March 2019), §2: Definitions 2.1 and 2.6, pp. 3–4, and the divisibility conditions in Theorem 2.8(b), p. 5.
