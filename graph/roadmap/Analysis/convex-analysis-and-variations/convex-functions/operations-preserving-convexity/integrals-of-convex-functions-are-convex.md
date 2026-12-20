# Integrals of convex functions are convex

Let $X$ be a measurable space with a measure $\mu$, and let $s$ be a convex subset of a real vector space $V$. Let $E$ be a real normed
space with a partial order compatible with addition and with multiplication by nonnegative real numbers, in which every
set $\{y \in E : y \ge c\}$ is closed; for example $E = \mathbb R$. Let $f : X \times V \to E$ be such that
$f(x, \cdot)$ is convex on $s$ for $\mu$-almost every $x \in X$, and $f(\cdot, a)$ is integrable for every $a \in s$.
Then the function

$$
a \mapsto \int_X f(x, a)\, d\mu(x)
$$

is convex on $s$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the result: [`MeasureTheory.integral_convexOn_of_integrand_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Basic.lean#L707 "MeasureTheory.integral_convexOn_of_integrand_ae").
