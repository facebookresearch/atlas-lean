# Mean-value estimate from Gâteaux derivatives along a segment

Let $f:U\to Y$ be Gâteaux differentiable on an open subset of a real Banach space $X$, with values in a real Banach space $Y$. Let $x,y\in U$ and suppose $z_t=y+t(x-y)$ lies in $U$ for every $0\le t\le1$. If the directional derivative maps along this segment are bounded linear maps with finite supremum of their operator norms, then

$$
 \|f(x)-f(y)\|\le M\|x-y\|,\qquad M=\sup_{0\le t\le1}\|D_G f(z_t)\|.
$$

## Depends on

- [Gâteaux derivative on an open subset of a Banach space](gateaux-derivative-on-a-banach-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../operator-theory/bounded-operators/bounded-linear-operator.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/supremum.md)

## Proof depends on

- [Gâteaux derivative on an open subset of a Banach space](gateaux-derivative-on-a-banach-space.md): for the path $g(t)=f(y+t(x-y))$ the difference quotient is the line quotient for $f$ in the single fixed direction $x-y$, so $g'(t)=D_G f(z_t)(x-y)$.
- [Endpoint bound for a path with bounded derivative on the unit interval](endpoint-bound-for-a-path-with-bounded-derivative.md): apply the path bound with derivative norm at most $M\|x-y\|$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=12), §13.3, Theorem 13.10 and its segment restriction, pp. 389–390; compare Theorem 13.4, p. 385.
