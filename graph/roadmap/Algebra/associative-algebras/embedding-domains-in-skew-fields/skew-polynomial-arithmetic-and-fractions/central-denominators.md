# Central polynomial denominators suffice for skew rational functions

Let $K$ be a field with a finite-order automorphism $\sigma$, let $r$ be its order, and let $F$ be its fixed field. Put $Y=X^r$, $A^+=K[X;\sigma]$ and $A=K[X^{\pm1};\sigma]$. The division ring of fractions of the skew Laurent ring $A$ is obtained from $A^+$ by inverting just the nonzero elements of the central polynomial ring $F[Y]$. Every skew rational function in it has a presentation

$$
D^{-1}P,\qquad P\in K[X;\sigma],\quad 0\ne D\in F[Y].
$$

The same division ring is obtained from $A$ by inverting the nonzero elements of its center $F[Y^{\pm1}]$.

## Depends on

- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Field](../../../rings-and-fields/field.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew polynomial ring over a field](center-of-the-skew-polynomial-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)

## Proof depends on

- [A skew Laurent polynomial has a common central multiple on both sides](central-multiple.md)
- [The center of a skew polynomial ring over a field](center-of-the-skew-polynomial-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Expansion

To pass from the central-multiple lemma to the fraction model, Caruso constructs the inverse of a nonzero central-denominator fraction and checks the factorization of a map that inverts all nonzero elements. A full expansion needs both this central localization construction and the extension formula (6) in Theorem 1.2.1, not just existence of some Ore division ring.

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://doi.org/10.5802/jep.169), *Journal de l’École polytechnique — Mathématiques* 8 (2021), 1159–1192, §1.2, Theorem 1.2.1, its proof and the polynomial numerator and denominator convention immediately below the proof, p. 1163; the fraction-field universal property is on p. 1162.
