# A multiplicative shift difference is detected by weighted pole coefficients

Fix a characteristic-zero field $K$ and $q\in K^\times$ that is not a root of unity. Let $f=a/b\in K(x)$, where $a,b\in K[x]$, $b\ne0$, and $\gcd(a,b)=1$. In the partial fractions over $\overline K$, write $P(x)$ for the polynomial part and keep the terms at the pole $0$, if present, separate. The **$q$-discrete residue at infinity** is $c=P(0)$, the constant coefficient of $P$.

Group the nonzero poles into orbits $[\beta]_q=\{q^\ell\beta:\ell\in\mathbb Z\}$. In each orbit containing a pole choose a nonzero representative $\beta$ so that all its poles have the form $q^\ell\beta$ with $\ell\ge0$. For $j\ge1$, denote the coefficient of $(x-q^\ell\beta)^{-j}$ by $c_{\beta,j,\ell}$, using zero for missing terms. With this representative the **$q$-discrete residue of order $j$** is

$$\operatorname{qres}_x(f,[\beta]_q,j)=\sum_{\ell\ge0}q^{-\ell j}c_{\beta,j,\ell}.$$

There is a $g\in K(x)$ with $f(x)=g(qx)-g(x)$ if and only if $c=0$ **and** this finite weighted sum vanishes for every nonzero pole orbit and every order $j$. In particular, the polynomial-part test is not an evaluation of $f$ at $0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md), for the substitution $x\mapsto qx$.
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md), for the action by integral powers of $q$.
- [Mem torsion units iff exists mem roots Of Unity](../../../../GroupTheory/abelian-groups/units-of-a-field-modulo-roots-of-unity/mem-torsion-units-iff-exists-mem-roots-o.md), for the excluded finite-order field units.
- [Partial fractions in an algebra where the factors are invertible](../partial-fractions-in-an-algebra.md), for the polynomial part and the partial-fraction coefficients over $\overline K$.

## Proof depends on

- [A polynomial of degree $n$ has a splitting field of degree at most $n!$](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/splitting-field-degree-at-most-factorial.md): split the squarefree part of the denominator.
- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md): the splitting field of the separable product of distinct monic irreducible factors is Galois.
- [Partial fractions in an algebra where the factors are invertible](../partial-fractions-in-an-algebra.md): split the polynomial part and the principal parts at distinct poles.
- [Scaling differences of Laurent polynomials](scaling-differences-of-laurent-polynomials.md), for the polynomial part and the pole at zero.
- [Weighted telescoping on a nonzero pole orbit](weighted-telescoping-on-a-nonzero-pole-orbit.md), separately at every order at the nonzero poles.
- [Descending a scaling difference by averaging](descending-a-scaling-difference-by-averaging.md), to obtain a solution over the original field.

## Expansion

Formalize the two vanishing conditions of Chen–Singer, arXiv:1203.4200v1, Proposition 2.10 (p. 9), with the weights of Definition 2.7.

## Related results

- [An additive shift difference is detected by sums of pole coefficients](residues-for-the-additive-shift.md)
- [Hermite reduction for rational function integration](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/hermite-reduction-rational-integration.md)

## Sources

- Shaoshi Chen and Michael F. Singer, [*Residues and telescopers for bivariate rational functions*](https://doi.org/10.1016/j.aam.2012.04.003), *Advances in Applied Mathematics* 49, no. 2 (2012), 111–133. Locators in the authors’ [arXiv:1203.4200v1](https://arxiv.org/pdf/1203.4200v1), *Residues and Telescopers for Rational Functions*: §2.3, decomposition (4) and Definition 2.7 (p. 7), Lemmas 2.8–2.9 (p. 8), and Proposition 2.10 (p. 9).
