# An additive shift difference is detected by sums of pole coefficients

Let $K$ be a field of characteristic zero, and write $f=a/b\in K(x)$ with $a,b\in K[x]$, $b\ne0$, and $\gcd(a,b)=1$. Take partial fractions in an algebraic closure $\overline K$. Group the poles into orbits under translation by integers. In each orbit meeting the roots of $b$, choose $\beta$ so that its poles can be written $\beta+\ell$ with $\ell\ge0$.

For $j\ge1$, let $c_{\beta,j,\ell}$ be the coefficient of $(x-(\beta+\ell))^{-j}$, taking it to be zero when that term is absent. The **discrete residue** for this orbit and order is the finite sum

$$\operatorname{dres}_x(f,[\beta],j)=\sum_{\ell\ge0}c_{\beta,j,\ell}.$$

There exists $g\in K(x)$ with $f(x)=g(x+1)-g(x)$ if and only if all these residues vanish. The sum is taken separately at each order within each orbit; there is no condition on the polynomial part of $f$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Rational function fields](../../../../FieldTheory/transcendental-extensions/exists-alg-equiv-apply-x-eq-moebius.md), for substitution of $x+1$ in the rational function field.
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md), for the partition of poles into translates of $\mathbb Z$.
- [Partial fractions in an algebra where the factors are invertible](../partial-fractions-in-an-algebra.md), for the partial-fraction coefficients over $\overline K$.

## Proof depends on

- [Every polynomial over a field has a splitting field](../../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md), to split the denominator before grouping its partial fractions.
- [The order-reversing Galois correspondence](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md), to descend the conjugation-invariant certificate from a finite Galois splitting field to $K(x)$.
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md), since shifting a pole by one keeps it in the same orbit.

Chen–Singer’s Lemma 2.4 treats one orbit at one order: in a difference the coefficient changes telescope, and a zero sum lets one successively remove the endpoint terms. In the proof of Proposition 2.5 the polynomial part has a polynomial antidifference in characteristic zero, and combining the contributions over conjugate roots gives an antidifference over $K$.

## Expansion

Formalize the orbit-by-orbit criterion of Chen–Singer, arXiv:1203.4200v1, Proposition 2.5 (pp. 6–7), using Lemma 2.4.

## Related results

- [Hermite reduction for rational function integration](../../../../Combinatorics/riordan-arrays-transforms/ore-algebras-and-symbolic-integration/hermite-reduction-rational-integration.md)
- [Partial fraction decomposition over $\mathbb{C}$](../rat-func-partial-fractions-complex.md)
- [The numerator at zero from a truncated power series](https://github.com/facebookresearch/atlas-lean/blob/a4f7c0cd6fdbaff0918e3a8ea44a0f3828590465/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/partial-fractions-at-a-repeated-pole-by-taylor-t/truncating-the-regular-factor.md)

## Sources

- Shaoshi Chen and Michael F. Singer, [*Residues and telescopers for bivariate rational functions*](https://doi.org/10.1016/j.aam.2012.04.003), *Advances in Applied Mathematics* 49, no. 2 (2012), 111–133. Locators in the authors’ [arXiv:1203.4200v1](https://arxiv.org/pdf/1203.4200v1), *Residues and Telescopers for Rational Functions*: §2.2, decomposition (3) and Definition 2.3 (p. 5), Lemma 2.4 and Proposition 2.5 (pp. 6–7).
- L. F. Matusevich, *Rational summation of rational functions*, Theorem 10 (not read; unverified); J. M. Ash and S. Catoiu, *Telescoping, rational-valued series, and zeta functions*, Corollary 1 (not read; unverified), as recalled in Chen–Singer, arXiv:1203.4200v1, Remark 2.6 (p. 7), for the prior additive criterion.
