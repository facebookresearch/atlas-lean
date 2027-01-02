# Mixing along a sequence on the two-torus

Let $X=\mathbb R^2/\mathbb Z^2$, and let $m$ be its Haar probability, given by the pushforward of Lebesgue measure on $[0,1)^2$ by the quotient map. For every integer $n\ge 1$, let $M_n$ be a $2\times2$ integer matrix of nonzero determinant and let $T_n$ be the toral map $[z]\mapsto[M_nz]$, with brackets denoting classes modulo $\mathbb Z^2$. The sequence $(M_n)_{n\ge1}$ is mixing on $X$ if for every $f,g\in L^2(X,m;\mathbb C)$,

$$
\lim_{n\to\infty}\int_X (f\circ T_n)g\,dm
=\left(\int_X f\,dm\right)\left(\int_X g\,dm\right).
$$

The test is bilinear, and $T_n$ is the map induced by $M_n$ alone.

## Depends on

- [Torus](../../lax-approximation-theorem/torus.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

None.

## Sources

- Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, Université Paris-Saclay M2 lecture notes, 2026–27 preliminary version, [PDF](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), §14.1, Exercise E.110, opening of part C, p. 408; §4, p. 101, for the probability measure.
