# Loss of multiplicity under a Hasse derivative

Let $F$ be a field, $n\ge1$ an integer, $P\in F[X_1,\ldots,X_n]$ nonzero and $a\in F^n$. For any $\alpha\in\mathbb N^n$, let $D^\alpha P$ be the coefficient of $Z^\alpha$ in $P(X+Z)$ and put $|\alpha|=\sum_i\alpha_i$. With multiplicity measured by the least total degree after translation to $a$,

$$
\operatorname{mult}(P,a)\le |\alpha|+\operatorname{mult}(D^\alpha P,a).
$$

The derivative may be zero, in which case the right side is infinite. No restriction on the characteristic of $F$ is needed.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Multivariate Hasse derivative](hasse-multiplicity-at-a-point.md)
- [Order of vanishing at a point](../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/multiplicity-of-a-hypersurface-at-a-point/order-at.md)

## Proof depends on

- The rule for iterated Hasse derivatives: for $\beta\in\mathbb N^n$, $D^\beta(D^\alpha P)$ is $D^{\alpha+\beta}P$ multiplied by $\prod_i\binom{\alpha_i+\beta_i}{\alpha_i}$ in $F$.

## Related results

- [Composing two Hasse derivatives](../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/composition.md), the iteration rule in one variable.

## Sources

- Anurag Bishnoi, [*Some contributions to incidence geometry and the polynomial method*](https://biblio.ugent.be/publication/8506191/file/8506192.pdf), PhD thesis, Ghent University (2016), Proposition 9.5.1(2) and Lemma 9.5.3, p. 124, specialized to a field.
- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf and Madhu Sudan, [*Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and Mergers*](https://arxiv.org/pdf/0901.2529v1), arXiv:0901.2529v1 (16 January 2009), Proposition 4(4) and Lemma 5 with their proofs, p. 7.
