# Polynomial collocation at distinct Runge–Kutta nodes

Fix integers $s\ge 1$ and $d\ge 0$, pairwise distinct nodes $c_1,\ldots,c_s\in[0,1]$, an initial time $t_0\in\mathbb R$, an initial state $y_0\in\mathbb R^d$ and a nonzero real step $h$ of either sign. Let $f:\mathbb R\times\mathbb R^d\to\mathbb R^d$ be any function. Write $t_i=t_0+c_i h$ for the stage times.

A *collocation polynomial* for these data is a map $u:\mathbb R\to\mathbb R^d$ whose coordinates are real polynomials of degree at most $s$ and which satisfies

$$
u(t_0)=y_0,\qquad u'(t_i)=f(t_i,u(t_i))\quad(1\le i\le s).
$$

The derivative is with respect to time, not the node coordinate. The zero polynomial is allowed. If $d=0$, there are no coordinate conditions.

## Depends on

- [Stage times of a Runge–Kutta method](../runge-kutta-method.md)
- [A derivative vector at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

None.

## Sources

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff Problems*, 2nd edition, Springer, 1993, Section II.7, on the equivalence of collocation methods with implicit Runge–Kutta methods (not read; unverified), for the notion of a collocation polynomial.
