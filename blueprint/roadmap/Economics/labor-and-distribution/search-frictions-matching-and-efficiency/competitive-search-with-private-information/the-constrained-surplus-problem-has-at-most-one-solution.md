
# The constrained surplus problem has at most one solution

In the [static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md), let $\mathcal F$ be the set of pairs $(\hat v, \theta)$ with $\hat v \ge -b$ and $\theta \in [0, \infty)$ on the free-entry curve $\frac{m(\theta)}{\theta} F(\hat v)(y - \hat v - b) = k$, with the ratio equal to $m'(0)$ at $\theta = 0$, and let $J$ be the expected surplus

$$J(\hat v, \theta) = m(\theta) \int_{\underline v}^{\hat v} (y - v - b)\, dF(v) + b - \theta k.$$

Then:

1. $J$ has at most one maximizer on $\mathcal F$ with $\theta > 0$;
2. if the market is active, that is some $\hat v_0 \ge -b$ has $m'(0) F(\hat v_0)(y - \hat v_0 - b) > k$, then $J$ has exactly one maximizer on $\mathcal F$, it has $\theta > 0$, and its value exceeds $b$.

## Depends on

- [Static competitive search economy with private match-specific disutility](static-competitive-search-economy-with-private-disutility.md)

## Proof depends on

- [Every static competitive search equilibrium solves the constrained surplus problem](every-static-equilibrium-solves-the-constrained-surplus-problem.md): the identity $J(\hat v, \theta) = m(\theta) R(\hat v) + b$ on $\mathcal F$, where $R(\hat v) = \int_{\underline v}^{\hat v} (\hat v - v)\, dF(v)$.
- [The constrained surplus problem has a solution when the market is active](the-constrained-surplus-problem-has-a-solution-when-the-market-is-active.md): existence in part 2.
- Mathlib (pinned), `Mathlib/Analysis/Calculus/Deriv/MeanValue.lean`: `strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg`, a function continuous on a convex subset of $\mathbb R$ with positive (negative) derivative at every interior point is strictly increasing (decreasing) there.
- Mathlib (pinned), `Mathlib/Analysis/Calculus/Deriv/Inverse.lean`: `HasDerivAt.of_local_left_inverse`, the derivative of a continuous local inverse of a function with nonzero derivative.

*Facts about $m$.* $m(0) = 0$, since $0 \le m(0) \le \min\{0, 1\}$. As $m' > 0$ and $m'' < 0$, $m'$ is strictly decreasing and $m(\theta) > \theta m'(\theta)$ for $\theta > 0$. So $q(\theta) = m(\theta)/\theta$ is continuous and strictly decreasing from $m'(0)$ to $0$, with derivative $q' = (\theta m' - m)/\theta^2 < 0$ on $(0, \infty)$; its inverse $q^{-1}$ on $(0, m'(0))$ is continuous, strictly decreasing and differentiable.

*Notation and reduction.* Put $H(\hat v) = F(\hat v)(y - \hat v - b)$, $c_0 = k/m'(0)$ and

$$I = \{\hat v : \hat v \ge -b,\ \underline v < \hat v < y - b,\ H(\hat v) > c_0\}.$$

A pair in $\mathcal F$ with $\theta > 0$ has $q(\theta) H(\hat v) = k$, so $H(\hat v) > c_0$ and $\underline v \le \hat v < y - b$. Either $\hat v \in I$ and $\theta = \theta(\hat v) = q^{-1}(k/H(\hat v))$, or $\hat v = \underline v$. The latter needs an atom of $F$ at $\underline v$ and gives one *corner pair*, with $J = b$ because $R(\underline v) = 0$. Every $\hat v \in I$ gives the pair $(\hat v, \theta(\hat v))$, with $J - b = G(\hat v) = m(\theta(\hat v)) R(\hat v) > 0$: $F(\hat v) > 0$ and $F$ has no atom at $\hat v > \underline v$. Also $R(\hat v) = \int_{\underline v}^{\hat v} F(v)\, dv$, so $R' = F$, as $F$ is continuous on $[\underline v, \infty)$.

*Step 1: $I$ is an interval.* On $(\underline v, \bar v)$, $F > 0$ and

$$H'(\hat v) = F(\hat v)\bigl(\Lambda(\hat v) - 1\bigr), \qquad \Lambda(\hat v) = \frac{y - b - \hat v}{F(\hat v)/f(\hat v)}.$$

$F/f$ is positive and, by the monotone hazard rate condition, strictly increasing (`strictMonoOn_of_deriv_pos`), so $\Lambda$ is strictly decreasing wherever $\hat v < y - b$. On $(\bar v, \infty)$, $F = 1$ and $H' = -1$. So there is $\hat v_1$ with $H' > 0$ below it and $H' < 0$ above it, except possibly at $\bar v$. $H$ is continuous, so it is strictly increasing up to $\hat v_1$ and strictly decreasing after (`strictMonoOn_of_deriv_pos`, `strictAntiOn_of_deriv_neg`, applied on each side of $\bar v$). Its superlevel set $\{H > c_0\}$ is therefore an interval, and so is $I$.

*Step 2: the sign of $G'$.* At every $\hat v \in I$ other than $\bar v$, $H$ is differentiable, and so is $\theta$ (`HasDerivAt.of_local_left_inverse`). Differentiating $q(\theta) H = k$ gives $\theta' = -q H'/(q' H)$. Substituting this in $G' = m'(\theta) \theta' R + m(\theta) F$ and using $m(\theta) H = \theta k$ gives

$$G'(\hat v) = \frac{m(\theta)\, \theta\, F(\hat v)}{\bigl(m(\theta) - \theta m'(\theta)\bigr) H(\hat v)}\, D(\hat v), \qquad D(\hat v) = k - m'(\theta(\hat v))\, I_2(\hat v), \qquad I_2 = H - \frac{R H'}{F}.$$

The prefactor is positive, so $G'$ has the sign of $D$.

*Step 3: $D$ changes sign at most once, from positive to negative.*

- Where $H' \ge 0$, $I_2 \le H$, so $m'(\theta) I_2 \le m'(\theta) H < q(\theta) H = k$ and $D > 0$.
- Where $H' < 0$ and $\hat v < \bar v$: $\theta$ is strictly decreasing, since $k/H$ increases and $q^{-1}$ decreases, so $m'(\theta)$ is strictly increasing. $I_2 = H + (1 - \Lambda) R$ is positive and has derivative $-\Lambda' R > 0$. So $m'(\theta) I_2$ is strictly increasing and $D$ strictly decreasing.
- Where $\hat v > \bar v$: $I_2 = H + R$ has derivative $-1 + 1 = 0$, so it is a positive constant, and $\theta$ is strictly decreasing; so $D$ is strictly decreasing.
- At $\bar v$: the left limit of $I_2$ is $H + (1 - \Lambda(\bar v^-)) R \le H + R$, the right limit, since $\Lambda(\bar v^-) = (y - b - \bar v) f(\bar v) \ge 0$. So $D$ can only jump down there.

Along the interval $I$, then, $D$ is positive up to some point $v^*$ and negative after it. $G$ is continuous on $I$ and differentiable off $\bar v$, so it is strictly increasing on $I \cap (-\infty, v^*]$ and strictly decreasing on $I \cap [v^*, \infty)$. This uses the two Mathlib monotonicity results on each piece, split at $\bar v$ when it lies in $I$. Hence $G$ has at most one maximizer on $I$.

*Part 1.* By the reduction, the pairs with $\theta > 0$ are the pairs $(\hat v, \theta(\hat v))$ for $\hat v \in I$, together with possibly the corner pair. If $I$ is nonempty, the corner pair, with $J = b < G + b$, is not a maximizer, and Step 3 leaves at most one. If $I$ is empty, the corner pair is the only pair with $\theta > 0$.

*Part 2.* A maximizer exists by the existence page. Pairs with $\theta = 0$ have $J = b$. The active point, moved into $(\underline v, y - b)$ as on the existence page, lies in $I$ and gives $J > b$. So every maximizer has $\theta > 0$ and value above $b$, and part 1 gives uniqueness.

## Sources
- V. Guerrieri, "Inefficient unemployment dynamics under asymmetric information", *Journal of Political Economy* 116(4):667–708, 2008, <https://doi.org/10.1086/591910> (version read: the typeset journal article on the author's site, <https://voices.uchicago.edu/veronicaguerrieri/files/2020/09/inefficient-unemployment.pdf>): the proof of Proposition 1 in the Appendix, Step 3 (uniqueness), and equations (3)–(5). The source parametrizes the first-order conditions by the multiplier and shows that two implicitly defined curves cross with opposite slopes at the solution. This page writes the same two conditions along the reduced one-variable problem: the free-entry curve $\theta(\hat v)$ and the tightness condition $m'(\theta) I_2(\hat v) = k$. It shows that the first is decreasing and the second increasing everywhere on the relevant range, which makes the crossing unique globally. No constraint qualification is needed, because the reduced problem has no constraint left.
