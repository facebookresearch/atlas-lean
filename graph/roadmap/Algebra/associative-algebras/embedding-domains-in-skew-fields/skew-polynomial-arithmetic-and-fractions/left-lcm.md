# Least common left multiples and the degree formula

Let $K$ be a field, $\sigma$ an automorphism of $K$, and $A=K[X;\sigma]$ with $Xa=\sigma(a)X$ for $a\in K$. For nonzero $f,g\in A$, there is a unique monic common left multiple $L$ that divides every common left multiple on the right. Thus $L=uf=vg$ for some $u,v\in A$, and every other common left multiple has the form $wL$. With $d$ the monic greatest common right divisor,

$$
\deg L+\deg d=\deg f+\deg g.
$$

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [A monic greatest common right divisor has a left Bézout expression](right-gcd-bezout.md)

## Proof depends on

- [A monic greatest common right divisor has a left Bézout expression](right-gcd-bezout.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)
- [A basis for quotients of nested left ideals in an Ore ring](left-ideal-quotient-basis.md)
- [First isomorphism theorem for modules](../../../modules/first-isomorphism-theorem-modules.md)
- [Nonzero commutative rings have invariant basis number](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/invariant-basis-number-of-nontrivial-of.md)

## Expansion

The common-multiple assertion in the Ore criterion does not supply the degree identity. The remaining prerequisite is uniqueness of the monic generator of a nonzero left ideal of $A$.

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, Theorem 2.8(c)–(d), p. 5; the multipliers defining the common multiple are on the left.
