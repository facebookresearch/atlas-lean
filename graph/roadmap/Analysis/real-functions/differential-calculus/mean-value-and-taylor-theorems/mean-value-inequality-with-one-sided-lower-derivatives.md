# Mean value inequality with one-sided lower derivatives

Let $a<b$ and $K$ be real numbers and let $f\colon[a,b]\to\mathbb R$ be continuous.

1. If

    $$
    \liminf_{h\downarrow0}\frac{f(t+h)-f(t)}h\le K\qquad\text{for every }t\in[a,b),
    $$

    then $f(b)-f(a)\le K(b-a)$.
2. If

    $$
    \liminf_{h\downarrow0}\frac{f(t)-f(t-h)}h\le K\qquad\text{for every }t\in(a,b],
    $$

    then $f(b)-f(a)\le K(b-a)$.

The lower limits can be $-\infty$. No differentiability is assumed. In particular the conclusion holds if the upper limits of the same quotients are at most $K$, or if $f$ has a one-sided derivative that is at most $K$ at these points.

## Depends on

None.

## Proof depends on

- A continuous function on $[a,b]$ that starts below a barrier $B$ with right derivative $B'$, and whose lower right slope limit is less than $B'$ wherever it meets the barrier, stays below it (Mathlib, `image_le_of_liminf_slope_right_lt_deriv_boundary'`); item 1 is the case of the affine barriers $B(t)=f(a)+(K+\varepsilon)(t-a)$ with $\varepsilon>0$, and item 2 follows by the reflection $u\mapsto-f(-u)$

## Related results

- [Mean value theorem for real functions](mean-value-theorem.md)

## Expansion

Compare the statement with a textbook account of the Dini derivatives.

## Sources

The statement and its proof are derived here.
