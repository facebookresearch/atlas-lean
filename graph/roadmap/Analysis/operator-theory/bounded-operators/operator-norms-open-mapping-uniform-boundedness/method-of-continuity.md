# Method of continuity for bounded linear operators

Let $X$ be a Banach space, $Y$ a normed space, and let $L_0, L_1 \colon X \to Y$ be bounded linear operators. For $0 \le t \le 1$ put $L_t = (1 - t) L_0 + t L_1$. Suppose that there is a constant $C$ with

$$
\|x\|_X \le C \|L_t x\|_Y \qquad \text{for all } x \in X \text{ and all } t \in [0, 1] .
$$

Then $L_0$ is surjective if and only if $L_1$ is surjective. In this case every $L_t$ is bijective with an inverse of norm at most $C$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](bounded-linear-operator.md)

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md), for the map whose fixed points solve $L_t x = y$

## Expansion

A good expansion shows that if $L_s$ is surjective, so is $L_t$ for all $t$ with $|t - s|$ below a bound that does not depend on $s$.

## Sources

- ATLAS, [Banach's fixed-point theorem: existence](../../../fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md), for the fixed-point theorem only. The main result is derived here.
