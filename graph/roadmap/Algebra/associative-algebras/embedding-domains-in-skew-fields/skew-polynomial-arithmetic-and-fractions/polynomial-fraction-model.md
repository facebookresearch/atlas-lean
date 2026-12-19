# Central polynomial denominators for skew rational functions

Let $K$ be a field and $\sigma$ an automorphism of finite order $r$. Let $F=\{a\in K:\sigma(a)=a\}$ and $Y=X^r$. With $Xa=\sigma(a)X$ for $a\in K$, write

$$
A^+=K[X;\sigma],\qquad A=K[X^{\pm1};\sigma],\qquad
Z^+=F[Y],\qquad Z=F[Y,Y^{-1}].
$$

Let $E=\operatorname{Frac}(Z)$, viewed also as a $Z^+$-algebra by the inclusion $Z^+\subset Z$.

The ring $A$ embeds in a division ring of fractions $\operatorname{Frac}(A)$, universal for unital ring maps out of $A$ that send every nonzero element to a unit. Inverting the nonzero elements of $Z^+$ in $A^+$ or the nonzero elements of $Z$ in $A$ gives this same division ring. More precisely, there are canonical ring isomorphisms

$$
E\otimes_{Z^+} A^+ \;\cong\; E\otimes_Z A \;\cong\; \operatorname{Frac}(A).
$$

The first map sends $u\otimes P$ to $u\otimes P$ using $A^+\subset A$, for $u\in E$ and $P\in A^+$. The second sends $1\otimes f$ to the image of $f\in A$. Identifying $A$ with its image, every $q\in\operatorname{Frac}(A)$, including zero, has a presentation

$$
q=D^{-1}P,\qquad P\in K[X;\sigma],\quad 0\ne D\in F[Y].
$$

## Depends on

- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md), with zero derivation.
- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew polynomial ring over a field](center-of-the-skew-polynomial-ring.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Extending a skew Laurent ring over its center](central-scalar-extension.md)
- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)

## Proof depends on

- [A single central denominator for a Laurent tensor](single-laurent-fraction.md)
- [Inverting a skew Laurent fraction by a central multiple](inverting-laurent-fractions.md)
- [Extending a ring map to skew fractions](extending-to-skew-fractions.md)
- [Tensoring with a localized semiring localizes a semimodule](localizing-by-tensor-product.md), for the polynomial model with $M=A^+$ and $S=Z^+\setminus\{0\}$.

## Sources

- Xavier Caruso, [*A theory of residues for skew rational functions*](https://jep.centre-mersenne.org/item/10.5802/jep.169.pdf), *Journal de l’École polytechnique — Mathématiques* **8** (2021), 1159–1192, §1, p. 1161, for the rings; §1.2, diagram (5), p. 1162, and Theorem 1.2.1, p. 1163, for the two tensor models. The paragraph immediately after the proof on p. 1163 uses polynomial numerators and central polynomial denominators to define degree.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, for the commutative scalar rings: [Laurent polynomials as a localization at the variable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Laurent.lean#L488 "LaurentPolynomial.isLocalization") and [a fraction field of a domain as a fraction field of its localization](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/LocalizationLocalization.lean#L277 "IsFractionRing.isFractionRing_of_isDomain_of_isLocalization").
