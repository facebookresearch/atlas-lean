# Skew polynomial division and central fractions

The position of a factor matters in a skew polynomial ring. Right division writes $f=qg+r$, with the divisor on the right; left division writes $f=gq+r$. For an automorphism of the coefficient field both divisions are available. When the automorphism has finite order, skew rational functions can be formed with denominators from a commutative polynomial ring in the center.

## Coefficients and sided division

- [Univariate skew-polynomial Ore ring](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/skew-polynomial-ore-ring.md)
- [Multiplication of skew monomials](monomial-products.md)
- [The twisted convolution product of skew polynomials](twisted-convolution.md)
- [Moving a power of the skew variable past a polynomial](moving-a-power.md)
- [Left Ore condition and skew field of fractions](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/left-ore-condition-and-skew-fraction-field.md)
- [A basis for quotients of nested left ideals in an Ore ring](left-ideal-quotient-basis.md)
- [Monic greatest common right divisor of skew polynomials](monic-common-right-divisor.md)
- [Remainders and left coefficient rows in extended right division](extended-right-division.md)
- [The coefficient rows track the two current remainders](left-row-tracking.md)
- [The last nonzero right remainder generates the sum of the left ideals](last-right-remainder.md)
- [A monic greatest common right divisor has a left Bézout expression](right-gcd-bezout.md)
- [Least common left multiples and the degree formula](left-lcm.md)

## Central denominators at finite order

Caruso’s proof of Lemma 1.2.2 uses a vector space rather than a quotient ring. Let $K$ be a field with an automorphism $\sigma$ of finite order $r$ and fixed field $F$. Put $B=K[X^{\pm1};\sigma]$ and $Y=X^r$. For $0\ne f\in B$, the finite dimension of $B/fB$ over $F$ gives a nontrivial linear relation among the classes of the powers of $Y$. The resulting polynomial in $Y$ belongs to the right ideal $fB$. Writing it as $fg$ with $g\in B$, Caruso shows that reversing the factors gives the same polynomial.

- [Skew Laurent polynomials with an invertible variable](skew-laurent-ring.md)
- [The center of a skew polynomial ring over a field](center-of-the-skew-polynomial-ring.md)
- [A coefficient test for central skew Laurent polynomials](coefficient-test-for-laurent-centrality.md)
- [The center of a skew Laurent polynomial ring over a field](center-of-the-skew-laurent-ring.md)
- [Finite dimension modulo a principal right ideal in a skew Laurent ring](finite-right-quotient.md)
- [A relation among central powers modulo a principal right ideal](central-power-relation.md)
- [A skew Laurent polynomial has a common central multiple on both sides](two-sided-central-multiple.md)
- [Extending a skew Laurent ring over its center](central-scalar-extension.md)
- [Tensoring with a localized semiring localizes a semimodule](localizing-by-tensor-product.md)
- [A single central denominator for a Laurent tensor](single-laurent-fraction.md)
- [Inverting a skew Laurent fraction by a central multiple](inverting-laurent-fractions.md)
- [Extending a ring map to skew fractions](extending-to-skew-fractions.md)
- [Central polynomial denominators for skew rational functions](polynomial-fraction-model.md)

## Sources

- Heide Gluesing-Luerssen, [*Introduction to Skew-Polynomial Rings and Skew-Cyclic Codes*](https://arxiv.org/pdf/1902.03516v2), survey, arXiv:1902.03516v2 (4 March 2019), §2, Definition 2.1 and Theorems 2.8–2.9, pp. 3–5.
- Xavier Caruso, [*A theory of residues for skew rational functions*](https://jep.centre-mersenne.org/item/10.5802/jep.169.pdf), *Journal de l’École polytechnique — Mathématiques* 8 (2021), 1159–1192, §§1.1–1.2, pp. 1161–1163, especially Lemma 1.2.2 and its proof, p. 1163.
