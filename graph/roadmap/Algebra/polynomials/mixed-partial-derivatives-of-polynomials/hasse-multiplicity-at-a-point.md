# Hasse multiplicity of a polynomial at a point

Let $F$ be a field, $n\ge1$ an integer, $P\in F[X_1,\ldots,X_n]$ and $a\in F^n$. For $\alpha\in\mathbb N^n$ put $|\alpha|=\sum_i\alpha_i$ and $Z^\alpha=\prod_i Z_i^{\alpha_i}$. Write $D^\alpha P$ for the Hasse derivative determined by the formal expansion

$$
P(X+Z)=\sum_{\alpha\in\mathbb N^n}(D^\alpha P)(X)Z^\alpha.
$$

The multiplicity $\operatorname{mult}(P,a)$ is the least $|\alpha|$ with $(D^\alpha P)(a)\ne0$, that is, the least total degree of a nonzero term of $P(a+Z)$. Set $\operatorname{mult}(0,a)=\infty$.

For $r\in\mathbb N$, multiplicity at least $r$ means that all coefficients of total degree less than $r$ in $P(a+Z)$ vanish. For $P\ne0$, the largest such $r$ is exactly the least total degree of a nonzero term of $P(a+Z)$. Multiplicity zero means $P(a)\ne0$.

## Depends on

- [Field](../../rings-and-fields/field.md)
- [Multivariate polynomials over a commutative semiring](../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Hasse differentiation of order $k$](../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md), for the one-variable convention.
- [Root of multiplicity $r$](../../../InformationTheory/error-correcting-codes/list-decoding/has-root-mult.md), for the two-variable vanishing condition.

## Proof depends on

None; this is a definition.

## Sources

- Anurag Bishnoi, [*Some contributions to incidence geometry and the polynomial method*](https://biblio.ugent.be/publication/8506191/file/8506192.pdf), PhD thesis, Ghent University (2016), §§9.5.1–9.5.2, pp. 123–124, especially (9.1), its translated form and the definition before Lemma 9.5.3.
- Manik Dhar, Zeev Dvir and Ben Lund, [*Simple Proofs for Furstenberg Sets Over Finite Fields*](https://arxiv.org/pdf/1909.03180v2), *Discrete Analysis* 2021:22, §2.2, Definitions 7 and 9, p. 5.
- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf and Madhu Sudan, [*Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and Mergers*](https://arxiv.org/pdf/0901.2529v1), arXiv:0901.2529v1 (16 January 2009), Definitions 2–3 and (1), p. 6.
