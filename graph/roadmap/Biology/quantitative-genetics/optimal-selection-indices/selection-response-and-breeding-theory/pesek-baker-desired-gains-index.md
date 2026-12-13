# Pesek-Baker desired-gains selection index

When the index is built on the traits being improved and their genetic covariance matrix is nonsingular, weights proportional to the inverse genetic covariance times a desired-gains vector produce responses exactly proportional to the desired gains.

Let $n$ traits have phenotypic covariance $P$ positive definite and additive genetic covariance $G$ positive definite, let $I=b^\top x$ with $b\ne0$ be selected with intensity $i>0$, so that the response vector is $R=iGb/\sqrt{b^\top Pb}$, and let $d\in\mathbb{R}^n\setminus\{0\}$ be a vector of desired relative gains.

**Theorem (Pesek and Baker, 1969).** Under the hypotheses above, $R$ is a positive multiple of $d$ if and only if

$$
b=\lambda\,G^{-1}d\qquad\text{for some }\lambda>0.
$$

The choice is unique up to positive scaling; the realized total gain then depends on $d^\top G^{-1}PG^{-1}d$.

## Depends on

None.

## Proof depends on

- [Hazel's selection index](../hazel-selection-index.md)
- [Lande's multivariate response, genetic-covariance form](../../lande-s-selection-gradient/selected-shift-breeding-eq-genetic-cov.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Expected response vector R = i G b / sd(I).
2. Solving R proportional to d for b.
3. Uniqueness up to positive scaling.

## Sources

- [J. Pesek and R. J. Baker, *Desired improvement in relation to selection indices*, Canadian Journal of Plant Science 49 (1969), 803-804](https://doi.org/10.4141/cjps69-137)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
