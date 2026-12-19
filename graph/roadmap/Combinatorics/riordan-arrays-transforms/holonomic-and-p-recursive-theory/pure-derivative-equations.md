# One differential equation per variable

Let $F\in K[[x_1,\ldots,x_m]]$ with $m\ge 1$ and $K$ a field of characteristic zero. The series $F$ is D-finite if and only if for every $1\le i\le m$ there are an integer $r_i\ge 0$ and polynomials $p_{i,0},\ldots,p_{i,r_i}\in K[x_1,\ldots,x_m]$ with $p_{i,r_i}\ne 0$ such that

$$
\sum_{j=0}^{r_i} p_{i,j}\,\partial_{x_i}^j F=0.
$$

The zeroth derivative is $F$. The coefficients may involve all the variables, but the derivatives in the $i$th equation involve only $x_i$.

## Depends on

- [D-finiteness in several variables](multivariate-d-finiteness.md)
- [Multivariate polynomials](../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Iterated formal partial derivatives](../../../RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/iterated-pderiv.md)

## Proof depends on

- [Commutation of formal partial derivatives](../../../RingTheory/formal-power-series/partial-derivatives-of-multivariate-power-series/pderiv-pderiv.md)

## Sources

- S. Melczer, [*An Invitation to Analytic Combinatorics: From One to Several Variables*](https://melczer.ca/files/Melczer-SubmittedManuscript.pdf), Springer (2021), September 2020 manuscript, Definition 3.13, pp. 105–106.
- S. Chen, M. Kauers and C. Koutschan, [*Creative Telescoping*](https://arxiv.org/pdf/2505.05345v1), Institut Henri Poincaré lecture notes, arXiv:2505.05345v1, §1.11, Lemma 38, p. 52.
