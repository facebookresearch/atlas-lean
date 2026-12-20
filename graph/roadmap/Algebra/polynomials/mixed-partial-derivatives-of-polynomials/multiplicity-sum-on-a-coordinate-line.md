# Sum of multiplicities on a coordinate line

Let $F$ be a field, $S\subseteq F$ finite and $n\ge2$ an integer. Write $X=(X_1,\ldots,X_{n-1})$. For an integer $t\ge0$ let

$$
P(X,T)=\sum_{j=0}^t P_j(X)T^j,\qquad P_j\in F[X],\quad P_t\ne0.
$$

Fix $u\in S^{n-1}$. With $\operatorname{mult}$ denoting order of vanishing at a point, one has

$$
\sum_{v\in S}\operatorname{mult}(P,(u,v))\le |S|\operatorname{mult}(P_t,u)+t.
$$

The summands use the full polynomial in $n$ variables, even if $P(u,T)$ is identically zero. There is no requirement that $P_t(u)\ne0$.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Order of vanishing at a point](../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/order-at.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Sum over a finite set](../../big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Multivariate Hasse derivative](hasse-multiplicity-at-a-point.md)
- [Loss of multiplicity under a Hasse derivative](multiplicity-after-a-hasse-derivative.md), for differentiation in the first $n-1$ variables.
- [Multiplicity under restriction to an affine line](multiplicity-on-an-affine-line.md), for the last coordinate after differentiation.
- [A polynomial over an integral domain has at most as many roots as its degree](../../zeros-of-polynomials/card-roots-le-degree.md), for the one-variable bound with multiplicities.
- Taking a Hasse derivative with last index zero acts separately on each coefficient $P_j$. For $m=\operatorname{mult}(P_t,u)$, the coefficient of $Z^\alpha$ in $P_t(u+Z)$ is $(D^\alpha P_t)(u)$, so there is an index $\alpha$ of weight $m$ with $(D^\alpha P_t)(u)\ne0$.

## Sources

- Anurag Bishnoi, [*Some contributions to incidence geometry and the polynomial method*](https://biblio.ugent.be/publication/8506191/file/8506192.pdf), PhD thesis, Ghent University (2016), §8.1, p. 109 (Condition (D) is automatic over a field), and Lemmas 9.5.7–9.5.8, pp. 125–126, with every coordinate set equal to $S$.
- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf and Madhu Sudan, [*Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and Mergers*](https://arxiv.org/pdf/0901.2529v1), arXiv:0901.2529v1 (16 January 2009), proof of Lemma 8, inequality (2), p. 9.
