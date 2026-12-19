# Infinitely many parameter pairs for one splitting field in the Hoshi–Miyake quartic family

Let $k$ be a field with $\operatorname{char}(k)\ne 2$, and let $M$ be an infinite field containing $k$. Choose an algebraic closure $\overline M$ of $M$. For $a,b\in M$, set

$$
f_{a,b}(X)=X^4+aX^2+bX+b.
$$

Write $\operatorname{Spl}_M(f)$ for the subfield of $\overline M$ generated over $M$ by the roots of $f$.

**Hoshi–Miyake, Corollary 3.5.** Fix a pair $(a,b)\in M^2$ for which $f_{a,b}$ is separable. The set

$$
\bigl\{(a',b')\in M^2:\operatorname{Spl}_M(f_{a',b'})=\operatorname{Spl}_M(f_{a,b})\bigr\}
$$

is infinite. The coefficient pairs vary, not the field $M$ or the splitting field being represented. There is no irreducibility hypothesis or prescribed Galois group for $f_{a,b}$.

## Depends on

- [Separable extension](../../../../extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extension.md)
- [Every field has an algebraic closure](../../../../extensions-and-closure/algebraic-closures/algebraic-closure-existence.md); using one such overfield for all pairs makes the conclusion an equality of subfields.
- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md): here it is the field obtained by adjoining all four roots, not only one of them.
- By [The discriminant as a symmetric function of the roots](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/discriminant.md), the nonzero-discriminant hypothesis $D_{a,b}\ne0$ in the paper says precisely that the four roots of $f_{a,b}$ are distinct.

## Proof depends on

- In the quadratic case of the Tschirnhausen transformation, Theorem 3.3(i) and (3.3) replace each root $T$ by $x+yT+zT^2$, where $x,y,z\in M$, $z\ne0$ and $p=2y/z$, producing coefficients $(a',b')$ as rational functions of $p$ (v3, pp. 12–13, 16).
- The denominator and discriminant calculation before Corollary 3.5 excludes only the roots of a nonzero polynomial in $p$ ([A polynomial over an integral domain has at most as many roots as its degree](../../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)), leaving infinitely many $p\in M$ for which the transformed polynomial is separable and has the original splitting field (v3, p. 13).
- [Quadratic coefficient formulas for the Hoshi–Miyake quartic](quadratic-coefficient-formulas.md)
- [Finite exceptional set for the Hoshi–Miyake quadratic transform](quadratic-transform-exceptional-parameters.md)

## Expansion


The quadratic coefficient formulas give the output pair for a parameter $p$, and the discriminant calculation excludes only finitely many inputs. It remains to show that a fixed output pair $(a',b')$ can come from only finitely many admissible inputs, so that infinitely many inputs yield infinitely many distinct pairs.

## Related results

- [Determining a quartic Galois group from its cubic resolvent](https://github.com/facebookresearch/atlas-lean/blob/97363a790089ff04869726e313b749306a9a2fad/graph/roadmap/FieldTheory/galois-theory/solvability-by-radicals/cubic-and-quartic-galois-groups/quartic-group-from-resolvent-degree.md) identifies the group of an irreducible separable quartic; the repetition result instead fixes a splitting field and varies the polynomial.

## Sources

- Akinari Hoshi and Katsuya Miyake, *On the field intersection problem of quartic generic polynomials via formal Tschirnhausen transformation*, *Commentarii Mathematici Universitatis Sancti Pauli* **58** (2009), no. 1, 51–89 (Zbl 1236.11090). Locators for [arXiv:0812.4807v3](https://arxiv.org/pdf/0812.4807v3): fields, quartic family and highlighted result, pp. 1–2; Theorem 3.3(i) and (3.3), p. 12; discriminant calculation and Corollary 3.5, p. 13; quadratic transformation in §3.2, p. 16.
