# Self-adjoint coordinate multiplication on the unit interval

Let $H=L^2([0,1],dx;\mathbb C)$ for Lebesgue measure. Let $M:H\to H$ be multiplication by the coordinate, so $(Mf)(x)=xf(x)$ almost everywhere. Then $M$ is bounded with operator norm $1$ and its Hilbert space adjoint satisfies $M^*=M$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Lebesgue measure on the real line](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Multiplication operator on $L^2$](../../../integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Proof depends on

- [Symmetry test for a bounded operator on a Hilbert space](symmetry-test-for-a-bounded-operator.md): test the inner products with the real coordinate in either slot.
- [Norm of a multiplication operator on L²](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md): use the essential supremum of the coordinate.
- [Lebesgue measure of a closed interval](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md): intervals immediately to the left of $1$ have positive length.

## Sources

- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, Chapter 8](https://www.math.ucdavis.edu/~hunter/book/ch8.pdf#page=10), World Scientific (2001), §8.3, Example 8.20, p. 196 (operator and adjoint).
- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=5), World Scientific (2001), §9.2, Example 9.5, p. 219 and the sentence introducing it (boundedness, exact norm and self-adjointness).
- [Mathlib, `MeasureTheory.L2.inner_def`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L2Space.lean#L133-L137), for the integral expression for the inner product.
