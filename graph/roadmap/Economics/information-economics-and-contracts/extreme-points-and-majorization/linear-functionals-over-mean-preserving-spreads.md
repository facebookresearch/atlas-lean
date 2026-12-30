# Linear functionals over mean-preserving spreads

In [majorization](majorizes.md), let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and right-continuous, with its set of [mean-preserving spreads](mean-preserving-spreads.md) $\mathrm{MPS}(f)$, $c : [0, 1] \to \mathbb{R}$ bounded and measurable, and consider maximizing $\int_0^1 c(x)h(x)\, dx$ over $h \in \mathrm{MPS}(f)$. Then:

1. if $c$ is non-decreasing, $f$ is a maximizer;
2. if $c$ is non-increasing, the constant $\mu_f = \int_0^1 f$ is a maximizer;
3. with $C(x) = \int_0^x c$ and $\operatorname{conv} C$ the largest convex function below $C$, if $g$ is an extreme point of $\mathrm{MPS}(f)$ with intervals $[\underline x_i, \bar x_i)$ as in [the extreme points of mean-preserving spreads](extreme-points-of-the-mean-preserving-spreads-of-a-function.md), $\operatorname{conv} C$ is affine on each $[\underline x_i, \bar x_i)$ and $\operatorname{conv} C = C$ elsewhere, then $g$ is a maximizer; if $f$ is strictly increasing, the converse holds.

## Proof sketch

For a bounded non-decreasing $c$ on an interval $[s_0, 1]$, changed on a countable (null) set to be right-continuous, and integrable $h$, writing $c(x) = c(s_0) + \nu((s_0, x])$ with $\nu$ the Lebesgue–Stieltjes measure of $c$ and exchanging the order of integration (Fubini–Tonelli, Mathlib `MeasureTheory.integral_integral_swap`) gives

$$
\int_{s_0}^1 c(x)h(x)\, dx = c(s_0)\int_{s_0}^1 h(x)\, dx + \int_{(s_0, 1]} \Big(\int_t^1 h(x)\, dx\Big)\, d\nu(t),
$$

and for non-increasing $c$ the same holds with $\nu \le 0$. For 1, every $h \in \mathrm{MPS}(f)$ has the same integral as $f$ and smaller tail integrals, so with $\nu \ge 0$ the right side is largest at $h = f$. For 2, a non-decreasing $h$ has $\int_t^1 h \ge (1 - t)\int_0^1 h = \int_t^1 \mu_f$, and with $\nu \le 0$ the right side is largest at the constant $\mu_f$, which lies in $\mathrm{MPS}(f)$. The proof above covers items 1 and 2.

## Depends on

- [Majorization of non-decreasing functions on the unit interval](majorizes.md)
- [The mean-preserving spreads of a non-decreasing function](mean-preserving-spreads.md)
- [Extreme points of the mean-preserving spreads of a function](extreme-points-of-the-mean-preserving-spreads-of-a-function.md)

## Proof depends on

None.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 3.2.1, problem (8), its three cases and Proposition 2. The source derives cases 1 and 2 from the Fan–Lorentz inequality; this page gives a direct argument.
