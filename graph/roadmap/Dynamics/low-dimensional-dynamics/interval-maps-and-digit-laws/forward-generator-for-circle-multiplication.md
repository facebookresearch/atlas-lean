# A forward generator for circle multiplication

Let $m\ge2$ be an integer and let $T_m(x)=mx\bmod 1$ on $X=\mathbb R/\mathbb Z$. Observe which of the $m$ intervals of $\xi=\mathcal D_m(1)$ contains the representative of a point in $[0,1)$. For every integer $n\ge1$, the common refinement of the first $n$ observations is

$$
\bigvee_{i=0}^{n-1} T_m^{-i}\xi
=\mathcal D_m(n)
=\left\{\left[\frac{k}{m^n},\frac{k+1}{m^n}\right):0\le k<m^n,\ k\in\mathbb Z\right\}.
$$

These refinements generate the Borel $\sigma$-algebra of $X$.

## Depends on

- [Integer multiplication and digit cells on the circle](circle-multiplication-and-digit-cells.md)
- [Borel sets](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable partition](../../ergodic-theory/kolmogorov-sinai-entropy/is-measurable-partition.md)
- [Dynamical refinement of a partition](../../ergodic-theory/kolmogorov-sinai-entropy/iterate-join.md)

## Proof depends on

None.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=104), École normale supérieure course notes, 20 February 2010 version, E.10.56(1), pp. 103–104, first display and generator assertion in the solution; §9.4, definition before Theorem 9.16.
