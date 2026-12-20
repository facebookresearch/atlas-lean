# Mean-value estimate from Gâteaux derivatives along a segment

Let $f:U\to Y$ be Gâteaux differentiable on an open subset of a real Banach space $X$, with values in a real Banach space $Y$. Let $x,y\in U$ and suppose $z_t=y+t(x-y)$ lies in $U$ for every $0\le t\le1$. If the directional derivative maps along this segment are bounded linear maps with finite supremum of their operator norms, then

$$
 \|f(x)-f(y)\|\le M\|x-y\|,\qquad M=\sup_{0\le t\le1}\|D_G f(z_t)\|.
$$

## Depends on

- [Gâteaux derivative on an open subset of a Banach space](gateaux-derivative-on-a-banach-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md)

## Proof depends on

- [A bound on derivatives on the nonnegative half-line gives a Lipschitz bound in time](../../../ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/norm-sub-le-of-deriv.md): the line quotient gives $g'(t)=D_G f(z_t)(x-y)$ for $g(t)=f(z_t)$, hence $\|g'(t)\|\le M\|x-y\|$. To apply the half-line bound, continue $g$ past $1$ by its tangent line there. The one-sided derivatives match at $1$, and beyond $1$ the derivative is constant with the same bound. Apply the estimate from $0$ to $1$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=12), §13.3, Theorem 13.10 and its segment restriction, pp. 389–390; compare Theorem 13.4, p. 385.
- [Pinned Mathlib interval mean-value bound](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/MeanValue.lean#L326 "norm_image_sub_le_of_norm_deriv_le_segment'"): the derivative need only exist within the interval and satisfy a finite bound; continuous differentiability and completeness of the target are not required.

## Related topics

- [Mean-value bound for a continuously differentiable Banach-valued path](mean-value-bound-for-a-continuously-differentiable-path.md): this is the estimate cited in the book, but its continuous-derivative hypothesis is not implied by Gâteaux differentiability along the segment.
