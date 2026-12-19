# One root ordering suffices for the fixed matrix class

**Lemma (Peruginelli, §4, proof of Proposition 4.1 and Remark 4.1).** Let $D$ be an integrally closed domain with fraction field $K$, and let $p\in D[X]$ be monic of degree $n\ge 1$. Fix one ordering $\alpha_1,\ldots,\alpha_n$ of its roots in a splitting field $F$ over $K$, listing each root with its multiplicity. Let $f\in K[X]$, and write $\Phi^k f$ for its $k$-th polynomial divided difference. If $\Phi^k f(\alpha_1,\ldots,\alpha_{k+1})$ is integral over $D$ for every $0\le k<n$, then $f$ takes every $n\times n$ matrix over $D$ with characteristic polynomial $p$ to a matrix over $D$.

## Depends on

- [Scalar polynomials taking integral matrix values](matrix-values.md)
- [Matrices with prescribed characteristic polynomial](prescribed-polynomial.md)
- [Polynomial divided differences at possibly repeated nodes](polynomial-differences.md)
- [Reading route: core graduate commutative algebra](../../../../RingTheory/ideals-and-constructions/core-commutative-algebra-reading-route.md), §6, for an integrally closed domain inside its fraction field.
- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)

## Proof depends on

- [Newton coefficients on an ordered list with repetitions](newton-coefficients.md)
- [Descending modular divisibility by a monic polynomial](monic-contraction.md)
- [A companion matrix tests the whole characteristic-polynomial class](fixed-class-test.md)
- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md)

## Proof

Write $f=g/d$ with $g\in D[X]$ and $0\ne d\in D$, and let $D_F$ be the integral closure of $D$ in $F$. All the roots lie in $D_F$ because $p$ is monic. The assumed integrality gives $\Phi^k g(\alpha_1,\ldots,\alpha_{k+1})\in dD_F$ for $0\le k<n$, since $g=df$.

If $g=0$, the result is immediate. Otherwise, append zeros in $D_F$ to the ordered root list as needed to obtain at least $\deg(g)+1$ nodes. Apply Newton's formula over $D_F$ (Peruginelli, §4, equation (6)). Every term of order less than $n$ lies in $dD_F[X]$ by the prefix conditions. Each term of order at least $n$ has coefficient in $D_F$, since $g\in D[X]\subseteq D_F[X]$ and its polynomial divided differences are evaluated at nodes in $D_F$. The product of linear factors in each such term contains $p=\prod_{j=1}^n(X-\alpha_j)$ as a factor in $D_F[X]$, so the term lies in $pD_F[X]$.

Thus $g$ is divisible by $p$ modulo $dD_F[X]$. Since $D_F\cap K=D$ by integral closedness, monic contraction gives the same divisibility modulo $dD[X]$. The fixed-class test now gives the asserted matrix integrality.

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §4, proof of Proposition 4.1, pp. 565–566, and Remark 4.1, p. 566, for the fixed ordering and integrality formulation; §3, Remark 3.2, p. 564, for descent.
