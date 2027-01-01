# Quadratic formula over a field

Let $K$ be a field of characteristic different from $2$, and let $a,b,c\in K$ with $a\ne 0$. Suppose the discriminant $b^2-4ac$ has a square root $s\in K$, possibly zero. Then for every $x\in K$,

$$
ax^2+bx+c=0
\quad\Longleftrightarrow\quad
x=\frac{-b+s}{2a}\quad\text{or}\quad x=\frac{-b-s}{2a}.
$$

Source: Mathlib, [`quadratic_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/QuadraticDiscriminant.lean#L82-L86).
