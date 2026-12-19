# A skew Laurent polynomial has a common central multiple on both sides

Let $K$ be a field, let $\sigma$ be an automorphism of finite order $r$, and let $F$ be its fixed field. Set $B=K[X^{\pm1};\sigma]$ and $Y=X^r$. Given a nonzero $f\in B$, there are $g\in B$ and a nonzero $N\in F[Y,Y^{-1}]$ such that

$$
fg=N=gf.
$$

The same $g$ works on both sides.

## Depends on

- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Field](../../../rings-and-fields/field.md)
- [Subfield](../../../rings-and-fields/subfield.md)
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)

## Proof depends on

- [Artin's degree formula for a fixed field](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../rings-and-fields/domain.md)
- [Quotient module](../../../modules/quotient-module.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [A linearly independent family is no larger than a finite spanning set](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md)

## Expansion

Caruso uses finite dimension of the vector-space quotient by the right ideal $fB$ over the fixed field to get a nontrivial relation among powers of $Y$. That finite-dimension step is still needed; the quotient is not assumed to be a ring. The degree of the coefficient field over the fixed field is covered by [Artin's degree formula for a fixed field](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md) (Caruso, §1, p. 1161, and Lemma 1.2.2, p. 1163).

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://doi.org/10.5802/jep.169), *Journal de l’École polytechnique — Mathématiques* 8 (2021), 1159–1192, §1.2, Lemma 1.2.2 and its proof, p. 1163; the nonzero case of the proof produces one factor and the same nonzero central multiple.
