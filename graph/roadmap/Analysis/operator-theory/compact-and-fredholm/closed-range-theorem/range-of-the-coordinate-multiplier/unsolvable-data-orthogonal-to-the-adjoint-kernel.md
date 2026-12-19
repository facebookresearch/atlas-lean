# Unsolvable data orthogonal to the adjoint kernel

Let $H=L^2([0,1],dx;\mathbb C)$ for Lebesgue measure. Let $M:H\to H$ be multiplication by the coordinate, so $(Mf)(x)=xf(x)$ almost everywhere. For this injective self-adjoint operator, $\ker M^*=\{0\}$, so every $g\in H$ is orthogonal to $\ker M^*$. Yet for some such $g$ the equation $Mf=g$ has no solution in $H$.

The range of $M$ is proper and dense in $H$ and is not closed. In particular $M$ is not Fredholm: here a bounded operator $A:H\to H$ is Fredholm when its range is closed and both $\ker A$ and $\ker A^*$ are finite dimensional.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Orthogonal complement in a Hilbert space](../../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Closure of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)
- [Self-adjoint coordinate multiplication on the unit interval](self-adjoint-coordinate-multiplier-on-the-unit-interval.md)
- [The coordinate multiplier on the unit interval has no eigenvalues](no-eigenvalues-for-the-unit-interval-multiplier.md)

## Proof depends on

- [Constants outside the shifted range](constants-outside-the-shifted-range.md): take the shift $\lambda=0$ to exclude nonzero constants.
- [Approximating data by cutoffs near the missing point](approximating-data-by-cutoffs-near-the-missing-point.md): take $\lambda=0$ for density.

## Sources

- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, Chapter 8](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=10), World Scientific (2001), §8.3, Example 8.20, p. 196 (adjoint kernel, orthogonality, nonsolvability and proper dense range), Definition 8.22 and the comparison following it, pp. 196–197 (Fredholm conditions and failure of closed range).
- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=5), World Scientific (2001), §9.2, Example 9.5, p. 219 (constant data and cutoff approximation at zero).

## Related topics

- [Multiplication by $x$ on $L^2([1,2])$ is bounded, bijective and self-adjoint](../../../integral-and-multiplication/multiplication-operators-on-l/continuous-bijective-self-adjoint-of-mul.md): the real case on an interval away from zero.
