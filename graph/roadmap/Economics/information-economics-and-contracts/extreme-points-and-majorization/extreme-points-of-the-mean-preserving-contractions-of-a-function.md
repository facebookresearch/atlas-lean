# Extreme points of the mean-preserving contractions of a function

In [majorization](majorizes.md), let $f : [0, 1] \to \mathbb{R}$ be non-decreasing and continuous, with its set of [mean-preserving contractions](mean-preserving-contractions.md) $\mathrm{MPC}(f)$. Then $g \in \mathrm{MPC}(f)$ is an extreme point of $\mathrm{MPC}(f)$ if and only if there are intervals $[\underline x_i, \bar x_i)$, possibly empty subintervals $[\underline y_i, \bar y_i) \subseteq [\underline x_i, \bar x_i)$ and numbers $v_i$, $i \in I$, such that for almost every $x \in [0, 1]$,

$$
g(x) = \begin{cases} f(x) & \text{if } x \notin \bigcup_{i \in I} [\underline x_i, \bar x_i), \\ f(\underline x_i) & \text{if } x \in [\underline x_i, \underline y_i), \\ v_i & \text{if } x \in [\underline y_i, \bar y_i), \\ f(\bar x_i) & \text{if } x \in [\bar y_i, \bar x_i). \end{cases}
$$

Moreover, a function $g$ of this form belongs to $\mathrm{MPC}(f)$ if for every $i$

1. $$(\bar y_i - \underline y_i)v_i = \int_{\underline x_i}^{\bar x_i} f(s)\, ds - f(\underline x_i)(\underline y_i - \underline x_i) - f(\bar x_i)(\bar x_i - \bar y_i);$$

2. $$f(\underline x_i)(\bar y_i - \underline x_i) + f(\bar x_i)(\bar x_i - \bar y_i) \le \int_{\underline x_i}^{\bar x_i} f(s)\, ds \le f(\underline x_i)(\underline y_i - \underline x_i) + f(\bar x_i)(\bar x_i - \underline y_i);$$

3. if $v_i \in (f(\underline y_i), f(\bar y_i))$, then every $m_i$ with $f(m_i) = v_i$ satisfies

    $$
    \int_{m_i}^{\bar x_i} f(s)\, ds \le v_i(\bar y_i - m_i) + f(\bar x_i)(\bar x_i - \bar y_i).
    $$

## Depends on

- [Majorization of non-decreasing functions on the unit interval](majorizes.md)
- [The mean-preserving contractions of a non-decreasing function](mean-preserving-contractions.md)

## Proof depends on

None.

## Sources

- A. Kleiner, B. Moldovanu and P. Strack, "Extreme points and majorization: economic applications", *Econometrica* 89(4) (2021), 1557–1593, <https://doi.org/10.3982/ECTA18312>: Section 2, Theorem 2 with conditions (3)–(6), with its proof in the Appendix.
