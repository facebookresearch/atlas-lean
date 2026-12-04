# The topological assumptions cannot be dropped from the saddle-value integral formula

Let $X = Y = [0,1]$ and $f(x,y,t) = t - x$ if $x \ge y$, $f(x,y,t) = y - t$ if $x < y$. For each $t$, the unique saddle point is $(x^*(t), y^*(t)) = (t,t)$ and the saddle value is $V(t) = 0$, so $V' \equiv 0$, while $f_t(x^*(t), y^*(t), t) = 1$ for all $t$; hence the integral formula of item 2 in the [integral envelope formula for saddle values](integral-envelope-formula-for-saddle-values.md) fails. Every hypothesis of that result holds except those involving the topologies: each $f(x,y,\cdot)$ is affine with slope $\pm 1$, so the family is absolutely continuous, equidifferentiable and bounded by $b \equiv 1$, but $f_t$ is not continuous in $x$ or $y$ for the usual topology on $[0,1]$, and the discrete topology, in which it is continuous, has no countable base on $[0,1]$.

## Proof sketch

$\inf_y f(x,y,t) = -|t - x|$ for $x < 1$ and $t - 1$ for $x = 1$, maximized only at $x = t$; $\sup_x f(x,y,t) = |t - y|$ for $y > 0$ and $t$ for $y = 0$, minimized only at $y = t$. At $(t,t)$ the branch $x \ge y$ applies, so $f_t = 1$.

## Depends on

- [Integral envelope formula for saddle values](integral-envelope-formula-for-saddle-values.md)
- [Saddle sets and the saddle value](saddle-sets-and-the-saddle-value.md)
- [Saddle point on a product of sets](saddle-point-on-a-product-of-sets.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.4, Example 4 (pp. 595–596).
