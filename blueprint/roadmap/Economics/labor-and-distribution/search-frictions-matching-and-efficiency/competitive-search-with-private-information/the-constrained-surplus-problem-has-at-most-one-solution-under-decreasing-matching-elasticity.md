
# The constrained surplus problem has at most one solution under decreasing matching elasticity

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), let $\mathcal F$ be the set of pairs $(\hat v, \theta)$ with $\hat v \ge -b$ and $\theta \in [0, \infty)$ on the free-entry curve $\frac{m(\theta)}{\theta} F(\hat v)(y - \hat v - b) = k$, with the ratio equal to $m'(0)$ at $\theta = 0$. Let $J$ be the expected surplus

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (y - v - b)\, dF(v) + b - \theta k.$$

Assume that the matching elasticity $\varepsilon(\theta) = \theta m'(\theta)/m(\theta)$ is non-increasing on $(0, \infty)$. Then:

1. $J$ has at most one maximizer on $\mathcal F$ with $\theta > 0$;
2. if the market is active, that is some $\hat v_0 \ge -b$ has $m'(0) F(\hat v_0)(y - \hat v_0 - b) > k$, then $J$ has exactly one maximizer on $\mathcal F$, and it has $\theta > 0$.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

- [Every static competitive search equilibrium solves the constrained surplus problem](every-static-equilibrium-solves-the-constrained-surplus-problem.md): the identity $J(\hat v, \theta) = m(\theta) R(\hat v) + b$ on $\mathcal F$, where $R(\hat v) = \int_{\underline v}^{\hat v} (\hat v - v)\, dF(v)$.
- [The constrained surplus problem has a solution when the market is active](the-constrained-surplus-problem-has-a-solution-when-the-market-is-active.md): existence in part 2.
- Mathlib (pinned), `Mathlib/Analysis/Convex/Deriv.lean`: `AntitoneOn.concaveOn_of_deriv`, a function continuous on a convex subset of $\mathbb R$, differentiable on its interior, with antitone derivative there, is concave; `StrictAntiOn.strictConcaveOn_of_deriv`, the strict version.
- Mathlib (pinned), `Mathlib/Analysis/Convex/Function.lean`: `StrictConcaveOn.eq_of_isMaxOn`, a strictly concave function has at most one maximizer.

*Notation.* Put $q(\theta) = m(\theta)/\theta$, $H(\hat v) = F(\hat v)(y - \hat v - b)$ and $c_0 = k/m'(0)$. Since $m(0) = 0$ and $m'' < 0$, $q$ is continuous and strictly decreasing from $m'(0)$ to $0$, so it is a bijection from $(0, \infty)$ onto $(0, m'(0))$. Moreover $m(\theta) > \theta m'(\theta)$, so $0 < \varepsilon < 1$.

*Reduction to one variable.* Let

$$I = \{\hat v : \hat v \ge -b,\ \underline v < \hat v < y - b,\ H(\hat v) > c_0\}.$$

A pair $(\hat v, \theta) \in \mathcal F$ with $\theta > 0$ has $q(\theta) H(\hat v) = k$ with $q(\theta) < m'(0)$, so $H(\hat v) > c_0$, $\underline v \le \hat v < y - b$ and $\theta = q^{-1}(k/H(\hat v))$. Either $\hat v \in I$, or $\hat v = \underline v$; the latter is possible only if $F$ has an atom at $\underline v$, and then there is exactly one such pair, the *corner pair*, with $J = m(\theta) R(\underline v) + b = b$ because $R(\underline v) = 0$. Conversely every $\hat v \in I$ gives a pair with $\theta > 0$. So the pairs with $\theta > 0$ other than the corner pair correspond to the points of $I$, and their maximizers to the maximizers on $I$ of

$$G(\hat v) = m\bigl(q^{-1}(k/H(\hat v))\bigr) R(\hat v),$$

which is positive on $I$: $F(\hat v) > 0$ and there is no atom at $\hat v > \underline v$, so $R(\hat v) > 0$. Also $R(\hat v) = \int_{\underline v}^{\hat v} F(v)\, dv$, because both sides vanish at $\underline v$ and have derivative $F$, which is continuous on $[\underline v, \infty)$.

*Step A: $\log F$ is concave on $(\underline v, \infty)$.* On $(\underline v, \bar v]$ its derivative $f/F$ is decreasing, by the monotone hazard rate condition, so it is concave there by `AntitoneOn.concaveOn_of_deriv`. On $[\bar v, \infty)$ it equals its maximum $0$. Take $x < z < y$ with $z = \lambda x + (1 - \lambda) y$, $x < \bar v < y$ and $z < \bar v$; the other cases are immediate. Then $z = \mu x + (1 - \mu)\bar v$ with $\mu = (\bar v - z)/(\bar v - x) \le \lambda = (y - z)/(y - x)$, because $t \mapsto (t - z)/(t - x)$ is increasing for $t > z$. So

$$\log F(z) \ge \mu \log F(x) \ge \lambda \log F(x),$$

since $\log F(x) \le 0$.

*Step B: $u = \log H$ is strictly concave on $(\underline v, y - b)$, and $I$ is an interval.* $\log(y - \hat v - b)$ is strictly concave, because its derivative $-1/(y - \hat v - b)$ is strictly decreasing (`StrictAntiOn.strictConcaveOn_of_deriv`). With Step A, the sum $u$ is strictly concave. $I$ is the intersection of an interval with the superlevel set $\{u > \log c_0\}$ of a concave function, so it is an interval.

*Step C: $\log R$ is concave on $(\underline v, \infty)$.* Its derivative is $F/R$, and $F/R$ is non-increasing:

- On $(\underline v, \bar v)$, the hazard rate condition gives $F(v) \le \frac{F(\hat v)}{f(\hat v)} f(v)$ for $v \le \hat v$. Integrating, $R(\hat v) \le F(\hat v)^2/f(\hat v)$, so $(F/R)' = (fR - F^2)/R^2 \le 0$.
- On $(\bar v, \infty)$, $F/R = 1/R$, which decreases.

$F/R$ is continuous, so it is non-increasing on the whole interval, and `AntitoneOn.concaveOn_of_deriv` applies.

*Step D: the outer function.* For $s > \log c_0$ let $\psi(s) = \log m\bigl(q^{-1}(k e^{-s})\bigr)$, so that $\log G = \psi \circ u + \log R$ on $I$. Parametrize by $\theta > 0$:

$$s = \sigma(\theta) = \log k + \log \theta - \log m(\theta), \qquad \psi(\sigma(\theta)) = \log m(\theta).$$

Here $\sigma'(\theta) = (1 - \varepsilon(\theta))/\theta > 0$, so $\sigma$ is a differentiable increasing bijection onto $(\log c_0, \infty)$, and

$$\psi'(\sigma(\theta)) = \frac{\varepsilon(\theta)}{1 - \varepsilon(\theta)} > 0.$$

So $\psi$ is strictly increasing. Its derivative is non-increasing in $s$, because $\varepsilon$ is non-increasing in $\theta$ and $\sigma$ is increasing, so $\psi$ is concave by `AntitoneOn.concaveOn_of_deriv`.

*Step E: $\log G$ is strictly concave on $I$.* For $x \ne y$ in $I$ and $\lambda \in (0, 1)$, Step B gives $u(\lambda x + (1 - \lambda) y) > \lambda u(x) + (1 - \lambda) u(y)$, and both sides lie in $(\log c_0, \infty)$. As $\psi$ is strictly increasing and concave,

$$\psi(u(\lambda x + (1 - \lambda) y)) > \psi(\lambda u(x) + (1 - \lambda) u(y)) \ge \lambda \psi(u(x)) + (1 - \lambda) \psi(u(y)).$$

So $\psi \circ u$ is strictly concave, and adding the concave $\log R$ (Step C) keeps it strictly concave.

*Part 1.* Since $\log$ is increasing, the maximizers of $G$ on $I$ are those of the strictly concave $\log G$, and there is at most one (`StrictConcaveOn.eq_of_isMaxOn`). The tightness of a maximizer is $q^{-1}(k/H(\hat v))$, so the maximizing pair is unique too. If a corner pair exists and $I$ is nonempty, the corner pair is not a maximizer, because its value $b$ is below $G(\hat v) + b$ for any $\hat v \in I$. If $I$ is empty, the corner pair is the only pair with $\theta > 0$. Either way there is at most one maximizer with $\theta > 0$.

*Part 2.* A maximizer exists by the existence page. Every pair with $\theta = 0$ has $J = b$. The active point $\hat v_0$, moved into $(\underline v, y - b)$ as on the existence page, gives a pair $(\hat v_0, \theta_0) \in \mathcal F$ with $\theta_0 > 0$ and $J = m(\theta_0) R(\hat v_0) + b > b$. So every maximizer has $\theta > 0$, and part 1 gives uniqueness.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): Proposition 1, equations (3)–(5), and the proof of Proposition 1 in the Appendix, Step 3 (uniqueness). The source argues from the first-order conditions and the slopes of two implicitly defined curves at the solution. This page instead proves strict log-concavity of the reduced objective. That needs the added hypothesis that the matching elasticity $\theta m'(\theta)/m(\theta)$ is non-increasing; the source does not assume it. The source's example $m(\theta) = 1 - e^{-\theta}$ has elasticity $\theta/(e^\theta - 1)$, which is decreasing, and constant-elasticity matching functions satisfy the hypothesis with equality. The monotone hazard rate condition enters through Steps A and C.
