# The discriminant of a polynomial fiber by critical values

Let $K$ be a field, $\psi\in K[X]$ of degree $\delta\ge1$ with leading coefficient $\alpha$, and assume $\delta\ne0$ in $K$. With $t$ an indeterminate and the critical values taken in $\overline K$, the identity in $\overline K[t]$ is

$$\operatorname{disc}_X(\psi(X)-t)=(-1)^{(\delta-1)(\delta-2)/2}\,\delta^{\delta}\alpha^{\delta-1}\prod_{\beta\in B_\psi}(t-\beta)^{M_\beta(\psi)}.$$

There is one factor per distinct critical value. Its exponent is the sum of the multiplicities of the corresponding roots of the derivative. The displayed scalar also applies to nonmonic $\psi$.

## Depends on

- [Adding derivative-root multiplicities above one critical value](critical-value-weights.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closure-existence.md)
- [Undergraduate ring theory: a reading guide](../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the characteristic of a field as a ring with identity.

## Proof depends on

- [Adding derivative-root multiplicities above one critical value](critical-value-weights.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)

## Expansion

The inputs for Aitken–Hajir–Maire, Proposition 3.1 (pp. 865–866), are the signed discriminant–resultant relation (3.2), evaluation at derivative roots by (3.1), and grouping the signed factors by critical value as in (3.4).

## Related results

- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)
- [Evaluation at the roots of a split polynomial computes the resultant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md)
- [The sign when the arguments of a resultant are exchanged](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/interchanging-the-two-polynomials.md)

## Sources

- W. Aitken, F. Hajir and C. Maire, [IMRN 2005, no. 14, 855–880](https://doi.org/10.1155/IMRN.2005.855), §3, Proposition 3.1, (3.3), p. 865, calculation (3.4), p. 866; (3.1)–(3.2) fix the resultant and discriminant conventions.
