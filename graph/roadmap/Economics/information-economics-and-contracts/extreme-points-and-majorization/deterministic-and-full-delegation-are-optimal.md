# Deterministic and full delegation are optimal

In [optimal delegation through majorization](optimal-delegation-through-majorization.md), with the density $f$ bounded so that $J$ is bounded:

1. if there are $a_1, a_2 \in [\underline a, \bar a]$ such that $J$ is non-increasing on $[\underline a, a_1]$ and on $[a_2, \bar a]$ and non-decreasing on $[a_1, a_2]$, then some deterministic mechanism is optimal;
2. if $J(\theta) = 1 - F(\theta) + (\gamma(\theta) - \theta)f(\theta)$ is non-increasing on $[0, 1]$, $\gamma(0) \le 0$ and $\gamma(1) \ge 1$, then full delegation, letting the agent choose any action in $[0, 1]$, is optimal.

## Proof sketch

For 2, $J(0^-) = 1 \ge 1 + \gamma(0)f(0) = J(0)$ and $J(1) = (\gamma(1) - 1)f(1) \ge 0 = J(1^+)$, so $J$ is non-increasing on $[\underline a, \bar a]$. By [linear functionals over mean-preserving contractions](linear-functionals-over-mean-preserving-contractions.md), item 1, on $[\underline a, \bar a]$, $a^\ast$ maximizes $V_P$ over $\mathrm{MPC}(a^\ast)$, so the optimal mean action is $\tilde\mu(\theta) = \theta$, and the variance formula gives $\tilde\sigma^2 = 0$: each type gets its own action. The proof above covers item 2.

## Depends on

- [Optimal delegation through majorization](optimal-delegation-through-majorization.md)

## Proof depends on

- [Optimal delegation through majorization](optimal-delegation-through-majorization.md)
- [Linear functionals over mean-preserving contractions](linear-functionals-over-mean-preserving-contractions.md)

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 4.3, Corollaries 4 and 5. For item 1 the source rewrites the objective as the integral of the convex–concave–convex function $-\int_{\underline a}^\theta J$ against $d\tilde\mu$ and applies Theorem 3 of Dworczak and Martini (2019); for item 2 this page uses the direct argument for linear functionals, applied on $[\underline a, \bar a]$, for which it assumes $f$ bounded.
