# A monic greatest common right divisor has a left Bézout expression

Let $K$ be a field, $\sigma$ an automorphism of $K$, and $A=K[X;\sigma]$ with $Xa=\sigma(a)X$ for $a\in K$. For $f,g\in A$ not both zero, there is a unique monic $d$ dividing both on the right, such that every common right divisor of $f$ and $g$ divides $d$ on the right. Here $h$ divides $f$ on the right when $f=uh$ for some $u\in A$, and monic means that the leading coefficient is one. There exist $u,v\in A$ such that

$$
d=uf+vg.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)

## Proof depends on

- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)

## Expansion

A proof following Theorem 2.8(b) still needs the extended right-division algorithm: carry left coefficients of the two inputs through the successive remainders, then normalize the last nonzero remainder.

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, Definition 2.6, p. 4, and Theorem 2.8(b), p. 5, for right divisibility and the monic normalization with left multipliers.
