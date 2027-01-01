# Linear functionals over mean-preserving contractions

In [majorization](majorizes.md), let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and continuous with $f(0) < f(1)$, with its set of [mean-preserving contractions](mean-preserving-contractions.md) $\mathrm{MPC}(f)$, $c : [0, 1] \to \mathbb{R}$ bounded and measurable, $C(x) = \int_0^x c$, and consider maximizing $\int_0^1 c(x)h(x)\, dx$ over $h \in \mathrm{MPC}(f)$. Then:

1. if $c$ is non-increasing, $f$ is a maximizer;
2. if $c$ is non-decreasing, the step function $g$ equal to $f(0)$ on $[0, \hat x)$ and $f(1)$ on $[\hat x, 1]$, where $\hat x f(0) + (1 - \hat x)f(1) = \int_0^1 f$, is a maximizer;
3. $g \in \mathrm{MPC}(f)$ is a maximizer if and only if there is a concave $\bar C \le C$ with $\bar C(0) = C(0)$, $\bar C(1) = C(1)$, $\int \bar C\, dg = \int C\, dg$ and $\int_0^1 \bar C'(x)g(x)\, dx = \int_0^1 \bar C'(x)f(x)\, dx$;
4. if $f$ is strictly increasing and $c$ continuous, and $g$ is an extreme point of $\mathrm{MPC}(f)$ with finitely many intervals $[\underline x_i, \bar x_i)$, ordered so that $\bar x_i < \underline x_{i+1}$, and subintervals $[\underline y_i, \bar y_i)$ as in [the extreme points of mean-preserving contractions](extreme-points-of-the-mean-preserving-contractions-of-a-function.md), then $g$ is a maximizer if and only if $c$ is non-increasing on the complement of $\bigcup_i [\underline x_i, \bar x_i)$,

    $$
    c(\underline y_i)(x - \underline y_i) \le \int_{\underline y_i}^x c(t)\, dt
    $$

    for each $i$ and each $x \in [\underline x_i, \bar x_i]$, and equality holds in this inequality at each $x \in \{\underline x_i, \bar y_i, \bar x_i\}$ other than $0$ and $1$.

## Proof sketch

For a bounded non-decreasing $c$ on an interval $[s_0, 1]$, changed on a countable (null) set to be right-continuous, and integrable $h$, writing $c(x) = c(s_0) + \nu((s_0, x])$ with $\nu$ the Lebesgue–Stieltjes measure of $c$ and exchanging the order of integration (Fubini–Tonelli, Mathlib `MeasureTheory.integral_integral_swap`) gives

$$
\int_{s_0}^1 c(x)h(x)\, dx = c(s_0)\int_{s_0}^1 h(x)\, dx + \int_{(s_0, 1]} \Big(\int_t^1 h(x)\, dx\Big)\, d\nu(t),
$$

and for non-increasing $c$ the same holds with $\nu \le 0$. For 1, every $h \in \mathrm{MPC}(f)$ has the same integral as $f$ and larger tail integrals, so with $\nu \le 0$ the right side is largest at $h = f$. For 2, $\hat x \in [0, 1]$ exists because $\int_0^1 f \in [f(0), f(1)]$; any $h$ with values in $[f(0), f(1)]$ and integral $\int_0^1 f$ has $\int_t^1 h \le \min\{(1 - t)f(1), \int_0^1 f - tf(0)\} = \int_t^1 g$. Applied to $f$ this shows $f \prec g$, so $g \in \mathrm{MPC}(f)$, and with $\nu \ge 0$ the right side is largest at $g$. The proof above covers items 1 and 2.

## Depends on

- [Majorization of non-decreasing functions on the unit interval](majorizes.md)
- [The mean-preserving contractions of a non-decreasing function](mean-preserving-contractions.md)
- [Extreme points of the mean-preserving contractions of a function](extreme-points-of-the-mean-preserving-contractions-of-a-function.md)

## Proof depends on

None.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 3.2.2, problem (9), its cases, Lemma 1 and Proposition 3. The source derives case 2 from the Fan–Lorentz inequality; this page gives a direct argument.
