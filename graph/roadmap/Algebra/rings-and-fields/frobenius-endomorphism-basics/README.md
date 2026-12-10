# The Frobenius endomorphism and its iterates

In a commutative ring of prime characteristic $p$, raising elements to the $p$th power preserves addition as well as multiplication. For example, in $\mathbb F_p[X]$ this gives $g(X)^p=g(X^p)$ (Milne, Theorem 5.10, proof, p. 66). Over a more general coefficient ring one must also raise the coefficients to the $p$th power.

## The power map

- [Exponential characteristic](exponential-characteristic.md)
- [The Frobenius power endomorphism](power-endomorphism.md)
- [Frobenius powers of sums of commuting elements](powers-of-commuting-sums.md)
- [Taking a Frobenius power term by term in a finite sum](finite-sums.md)
- [Adding iteration indices composes the Frobenius endomorphisms](composition.md)

## Maps and coefficients

- [Multiplicative maps commute with iterated Frobenius](multiplicative-maps.md)
- [Iterated Frobenius as a semilinear map on an algebra](semilinearity.md)
- [Frobenius on polynomial coefficients and exponents](polynomial-coefficients.md)

## What reducedness gives

- [Injectivity of Frobenius iterates in a reduced ring](reduced-rings.md)
- [Removing characteristic factors from a roots-of-unity equation](roots-of-unity.md)
- [Every element of a finite reduced ring of characteristic two is a square](square-roots.md)

## Related reading

- [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](https://github.com/facebookresearch/atlas-lean/blob/c18cb45396115c525de76feb810243cbc235d8e4/graph/roadmap/FieldTheory/finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md)
- [Frobenius on a perfect field is bijective](https://github.com/facebookresearch/atlas-lean/blob/ef26e3023e306ae996d1c89067bd85e724ef0857/graph/roadmap/FieldTheory/extensions-and-closure/separable-contraction-of-irreducible-polynomials/perfect-implies-bijective-frobenius.md)
- [The elementwise power test for pure inseparability](https://github.com/facebookresearch/atlas-lean/blob/d29070791b14256d379fbbebeb4f049b7d76d3c1/graph/roadmap/FieldTheory/extensions-and-closure/purely-inseparable-extensions-basics/power-test.md)

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), §1.4, pp. 9–10; Example 2.10, p. 29; Theorem 5.10, proof, p. 66.
- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2 (2008), Example 7.48, p. 194; Theorem 19.7, p. 512.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0CC7](https://stacks.math.columbia.edu/tag/0CC7), proof of Lemma 33.36.2.
