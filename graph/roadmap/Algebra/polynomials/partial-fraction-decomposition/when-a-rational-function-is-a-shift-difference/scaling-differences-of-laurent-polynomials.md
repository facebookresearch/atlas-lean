# Scaling differences of Laurent polynomials

Let $E$ be a field and $q\in E^\times$ of infinite multiplicative order. For a
Laurent polynomial $h(x)=\sum_{m\in\mathbb Z}a_mx^m$ with only finitely many
nonzero coefficients, there is a Laurent polynomial $b$ over $E$ with
$h(x)=b(qx)-b(x)$ exactly when $a_0=0$. In that case all Laurent polynomial
solutions are

$$
b(x)=C+\sum_{m\ne0}\frac{a_m}{q^m-1}x^m,\qquad C\in E.
$$

In particular negative exponents give no further obstruction.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md)
- [Mem torsion units iff exists mem roots Of Unity](../../../../GroupTheory/abelian-groups/units-of-a-field-modulo-roots-of-unity/mem-torsion-units-iff-exists-mem-roots-o.md)

## Proof depends on

- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md): substitution sends each integral power of $x$ to $q^m x^m$.

## Expansion

Check coefficient comparison after clearing negative powers, and verify the formula
for a pole at zero as well as for the polynomial part.

## Sources

For comparison see Shaoshi Chen and Michael F. Singer, *Residues and Telescopers
for Rational Functions*, arXiv:1203.4200v1, §2.3, Lemma 2.8, p. 8.
