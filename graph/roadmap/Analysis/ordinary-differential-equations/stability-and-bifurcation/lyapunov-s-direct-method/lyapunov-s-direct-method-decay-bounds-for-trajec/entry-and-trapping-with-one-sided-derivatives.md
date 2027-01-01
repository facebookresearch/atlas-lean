# Entry and trapping below a level with one-sided derivatives

Let $f\colon[0,\infty)\to\mathbb R$ be continuous, let $c\in\mathbb R$ and $\delta>0$, and put $T=\max\{0,(f(0)-c)/\delta\}$.

1. **Left derivatives.** Suppose that

    $$
    \liminf_{h\downarrow0}\frac{f(t)-f(t-h)}h\le-\delta\qquad\text{at every }t>0\text{ with }f(t)\ge c .
    $$

    If $f(s)<c$ for some $s\ge0$, then $f(t)<c$ for all $t\ge s$. Moreover $f(t)<c$ for all $t>T$.
2. **Right derivatives.** Suppose that

    $$
    \liminf_{h\downarrow0}\frac{f(t+h)-f(t)}h\le-\delta\qquad\text{at every }t\ge0\text{ with }f(t)\ge c .
    $$

    If $f(s)\le c$ for some $s\ge0$, then $f(t)\le c$ for all $t\ge s$. Moreover $f(t)\le c$ for all $t\ge T$.

The strict inequalities of item 1 can fail under the hypothesis of item 2, even if it holds for the upper limit: the function can reach the level $c$ from below and turn down there.

If $f$ is differentiable, both hypotheses say that $f'(t)\le-\delta$ where $f(t)\ge c$, apart from the point $t=0$ in item 1. This is the case of [Entry time and trapping below a level of uniform decrease](entry-time-below-a-level-of-uniform-decrease.md).

## Depends on

None.

## Proof depends on

- [Mean value inequality with one-sided lower derivatives](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-inequality-with-one-sided-lower-derivatives.md)

## Expansion

Compare the statement with a textbook account of Lyapunov functions that are only continuous along solutions.

## Sources

The statement and its proof are derived here.
