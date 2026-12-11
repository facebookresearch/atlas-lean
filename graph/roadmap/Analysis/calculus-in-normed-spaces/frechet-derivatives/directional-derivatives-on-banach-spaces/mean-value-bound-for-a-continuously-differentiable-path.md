# Mean-value bound for a continuously differentiable Banach-valued path

Let $[a,b]$ be a bounded closed interval in $\mathbb R$ with $a\le b$. Let $g$ be a continuously differentiable path on an open interval containing $[a,b]$, with values in a Banach space $Y$. Then

$$\|g(b)-g(a)\|\le (b-a)\sup_{a\le t\le b}\|g'(t)\|.$$

## Depends on

- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/supremum.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the endpoint difference is the integral of the continuous derivative.
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): integrate the scalar bound on the derivative norm.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=8), §13.2, Theorem 13.4 and its proof on printed p. 385, using (13.12)–(13.13), pp. 383–384.
- [Pinned Mathlib interval mean-value bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L326 "norm_image_sub_le_of_norm_deriv_le_segment'"): the derivative need only exist within the interval and satisfy a finite bound; continuous differentiability and completeness of the target are not required.
