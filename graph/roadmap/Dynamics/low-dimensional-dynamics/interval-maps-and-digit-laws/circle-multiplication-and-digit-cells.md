# Integer multiplication and digit cells on the circle

Use the representative in $[0,1)$ of each point of the circle $X=\mathbb R/\mathbb Z$. For an integer $m\ge 2$ let $T_m:X\to X$ be multiplication by $m$ modulo one. For integers $d\ge 1$ and $0\le k<m^d$, define the cell

$$
D_m(k,d)=\left[\frac{k}{m^d},\frac{k+1}{m^d}\right).
$$

Write $\mathcal D_m(d)$ for the partition into these cells. In base two write $T=T_2$ and $I_{k,d}=D_2(k,d)$. At binary depth zero the cell formula reads $I_{0,0}=[0,1)$. The cut point has representative $0$, not $1$.

## Depends on

- [The one-dimensional torus](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [Borel sets](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable partition](../../ergodic-theory/kolmogorov-sinai-entropy/is-measurable-partition.md)
- [Dyadic intervals](../../../Analysis/harmonic-analysis/real-variable-methods/dyadic-maximal-function/dyadic-interval.md) for the representatives when $m=2$, with level $d$ and index $k$.

## Proof depends on

None.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=103), École normale supérieure course notes, 20 February 2010 version, E.10.56, pp. 103–104, especially the partition in solution (1); E.6.34, p. 55, for the binary notation.
