# Linear lower separation of two transverse parametrized arcs at one pair

Let $I,J\subseteq\mathbb R$ be open intervals. Suppose $s:I\to\mathbb R^2$ and $u:J\to\mathbb R^2$ satisfy $s(r_0)=u(t_0)$ for $r_0\in I$ and $t_0\in J$. Assume that $s$ is differentiable at $r_0$ and $u$ at $t_0$. Write $v=s'(r_0)$ and $w=u'(t_0)$.

The velocities $v,w$ are linearly independent, that is, $v_1w_2-v_2w_1\ne 0$, if and only if there exist $c>0$ and $\delta>0$ such that for all $r\in I$ and $t\in J$ with $|r-r_0|+|t-t_0|<\delta$,

$$
\|u(t)-s(r)\|_2\ge c\bigl(|r-r_0|+|t-t_0|\bigr).
$$

Here $\|\cdot\|_2$ is the Euclidean norm. The estimate includes pairs with either or both parameters unchanged. Neither direction requires differentiability away from the given pair.

## Depends on

- [The Euclidean plane](plane.md)
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Linearly independent family](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [The triangle inequality in a normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Sources

The equivalence is derived here. The linked definition supplies the velocity convention only (not read; unverified).
