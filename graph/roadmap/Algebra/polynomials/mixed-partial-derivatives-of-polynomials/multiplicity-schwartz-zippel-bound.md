# Sum of root multiplicities on a finite grid

Let $F$ be a field, let $n\ge 1$ and $d\ge 0$ be integers, and let $P\in F[X_1,\ldots,X_n]$ be a nonzero polynomial of total degree at most $d$. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)\in\mathbb N^n$, write $|\alpha|=\sum_j\alpha_j$. The Hasse derivative $P^{(\alpha)}(X)$ is the coefficient of $Z_1^{\alpha_1}\cdots Z_n^{\alpha_n}$ in $P(X+Z)$.

At a point $a\in F^n$, the multiplicity $\operatorname{mult}(P,a)$ is the largest integer $M$ for which $P^{(\alpha)}(a)=0$ whenever $|\alpha|<M$. Equivalently, for this nonzero $P$, it is the least total degree of a nonzero term of $P(a+Z)$. A point where $P(a)\ne 0$ has multiplicity zero. The zero polynomial has infinite multiplicity by convention and is excluded from the bound.

For every finite subset $S\subseteq F$,

$$
\sum_{a\in S^n}\operatorname{mult}(P,a)\;\le\; d\,|S|^{n-1}.
$$

The sum counts orders of vanishing, not just distinct zeros. The field may have positive characteristic, and the hypothesis that $P$ is nonzero concerns the polynomial, not its values on the grid.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Multivariate Hasse derivative](hasse-multiplicity-at-a-point.md)
- [Order of vanishing at a point](../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/order-at.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Sum over a finite set](../../big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Sum of multiplicities on a coordinate line](multiplicity-sum-on-a-coordinate-line.md), for the induction step in the last variable.
- [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md), for the one-variable bound with multiplicities.
- In one variable the absence of terms below degree $r$ after translation by $a$ means divisibility by $(X-a)^r$. In the induction step the leading coefficient in the last variable has total degree at most $d-t$ when that variable has degree $t$.

## Related results

- Mathlib, [`MvPolynomial.schwartz_zippel_totalDegree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean#L192-L202 "MvPolynomial.schwartz_zippel_totalDegree"), bounds the fraction of zeros on a nonempty grid, counting each point only once.

## Sources

- Anurag Bishnoi, [*Some contributions to incidence geometry and the polynomial method*](https://biblio.ugent.be/publication/8506191/file/8506192.pdf), PhD thesis, Ghent University (2016), Lemma 9.5.8, p. 126, and Theorem 9.5.10 with Remark (3), p. 127, for a field and equal coordinate sets.
- Manik Dhar, Zeev Dvir and Ben Lund, [*Simple Proofs for Furstenberg Sets Over Finite Fields*](https://arxiv.org/pdf/1909.03180v2), *Discrete Analysis* 2021:22, §2.2, Lemma 11, p. 5, for the bound with a degree upper limit.
- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf and Madhu Sudan, [*Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and Mergers*](https://arxiv.org/pdf/0901.2529v1), arXiv:0901.2529v1 (16 January 2009), Lemma 8 and its proof, p. 9. [Journal edition](https://doi.org/10.1137/100783704), *SIAM Journal on Computing* **42** (2013), no. 6, 2305–2328 (not read; unverified).
- Mathlib, [`Polynomial.le_rootMultiplicity_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Div.lean#L563-L570 "Polynomial.le_rootMultiplicity_iff") and [`Polynomial.count_roots`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L96-L100 "Polynomial.count_roots"), for divisibility and the count in the univariate root multiset.
