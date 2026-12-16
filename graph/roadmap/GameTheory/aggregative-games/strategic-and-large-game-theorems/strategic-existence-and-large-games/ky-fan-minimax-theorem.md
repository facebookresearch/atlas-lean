# Ky Fan's minimax theorem for convex-concave-like functions

Ky Fan's minimax theorem removes all linear structure from von Neumann's theorem: lower semicontinuity on a compact Hausdorff space and convex-like and concave-like behavior suffice for the minimax equality.

**Setting.** Let $X$ be a nonempty compact Hausdorff space, $Y$ a nonempty set, and $f:X\times Y\to\mathbb{R}$ such that $x\mapsto f(x,y)$ is lower semicontinuous for every $y\in Y$. The function $f$ is convex-like on $X$ if for all $x_1,x_2\in X$ and $\lambda\in[0,1]$ there is $x_0\in X$ with $f(x_0,y)\le\lambda f(x_1,y)+(1-\lambda)f(x_2,y)$ for all $y\in Y$. It is concave-like on $Y$ if for all $y_1,y_2\in Y$ and $\lambda\in[0,1]$ there is $y_0\in Y$ with $f(x,y_0)\ge\lambda f(x,y_1)+(1-\lambda)f(x,y_2)$ for all $x\in X$.

**Theorem (Fan 1953).** If $f$ is convex-like on $X$ and concave-like on $Y$, then

$$
\min_{x\in X}\sup_{y\in Y}f(x,y)=\sup_{y\in Y}\min_{x\in X}f(x,y).
$$

Both minima are attained, because $x\mapsto f(x,y)$ and $x\mapsto\sup_yf(x,y)$ are lower semicontinuous on the compact space $X$; the common value lies in $(-\infty,+\infty]$. When $Y$ is also compact Hausdorff and $f$ is upper semicontinuous in $y$, the suprema are maxima.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Fan, K. (1953). Minimax theorems. Proceedings of the National Academy of Sciences 39, 42-47](https://doi.org/10.1073/pnas.39.1.42)
