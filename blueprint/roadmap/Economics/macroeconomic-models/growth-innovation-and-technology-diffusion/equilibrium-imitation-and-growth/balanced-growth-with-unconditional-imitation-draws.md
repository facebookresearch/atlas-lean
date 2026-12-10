# Balanced growth with unconditional imitation draws

Modify the [imitation economy with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md) so that a
searching firm draws from the unconditional cross-sectional distribution $F_t$ and keeps the better of the draw and its current
productivity, and so that the subsidy is proportional to the search threshold:

$$V_t(z) = \max\Bigl\{(1 - \tau)z + \tfrac{1}{1 + r}V_{t+1}(z),\ \varsigma m_{t+1} + \tfrac{1}{1 + r}\int V_{t+1}(\max\{z', z\})\,dF_t(z')\Bigr\}.$$

Firms with $z \le m_{t+1}$ search. A searcher whose draw is below $m_{t+1}$ keeps a productivity below $m_{t+1}$ and searches again. Let
$S_t = F_t(m_{t+1})$ be the mass of searchers and $\bar S_t = F_t(m_t)$ the mass left behind by earlier bad draws. Above $m_t$ the distribution
conditional on $z > m_t$ evolves by truncation, $\hat f_t(z) = f_0(z)/(1 - F_0(m_t))$. The masses satisfy

$$S_t = \bar S_t + (1 - \bar S_t)\hat F_t(m_{t+1}),\qquad \bar S_{t+1} = S_tF_t(m_{t+1}) = S_t^2 .$$

Consider a balanced growth path: $\hat F_t$ is Pareto with minimum $m_t$ and shape $\alpha > 1$, $m_t = m_0g^t$ with $g > 1$, the masses are constant
($S_t = S$, $\bar S_t = \bar S$), the interest rate is constant with $R = 1 + r > g$, and the value of a searching firm is $V_t(z) = m_tW + \varsigma m_{t+1}$
on $[m_t, m_{t+1}]$ for a constant $W$. Then:

1. $S = g^\alpha - 1$ and $\bar S = (g^\alpha - 1)^2$, which requires $1 < g^\alpha < 2$.

2. For $z \in (m_{t+s}, m_{t+s+1}]$, $s \ge 0$:

    $$V_t(z) = (1 - \tau)\frac{R}{r}\bigl(1 - R^{-s}\bigr)z + R^{-s}m_{t+s}(W + g\varsigma),\qquad W = \frac{g\bigl[(1 - \tau) - \varsigma(1 - g/R)\bigr]}{1 - g/R} .$$

*Proof.* Part 1: a Pareto $\hat F_t$ with minimum $m_t$ gives $\hat F_t(m_{t+1}) = 1 - g^{-\alpha}$. With constant masses, $\bar S = S^2$ and
$S = S^2 + (1 - S^2)(1 - g^{-\alpha})$. Then $S(1 - S) = (1 - S)(1 + S)(1 - g^{-\alpha})$, and since $S < 1$, $S = (1 + S)(1 - g^{-\alpha})$, that is
$S = g^\alpha - 1$.

Part 2: write $X_t = m_tW + \varsigma m_{t+1} = m_t(W + g\varsigma)$ for the value of searching. The formula for $V_t$ follows by induction on $s$ from the
production branch $V_t(z) = (1 - \tau)z + V_{t+1}(z)/R$, as for the
[value function of a firm on the balanced growth path](value-function-of-a-firm-on-the-balanced-growth-path.md). At the threshold $z = m_{t+1}$ the
firm is indifferent, $X_t = (1 - \tau)m_{t+1} + X_{t+1}/R$. Dividing by $m_t$ gives $(W + g\varsigma)(1 - g/R) = (1 - \tau)g$, which is the formula for $W$. $\square$

The source (online Appendix G) sets up this variant in (G1)–(G14) and gives (G25)–(G26) for $W$ and (G28)–(G31) for the masses, which match parts 1–2.
Its implicit equation (G36) for the growth factor is not stated here. At the
stationary no-growth state the draws have support $[m, \infty)$ as in the baseline, so the source's no-growth bound (G37)–(G38) is the condition of
[growth stops with a bounded productivity distribution, and stationary no-search states](growth-stops-with-a-bounded-or-thin-tailed-productivity-distribution.md), part 2.
Its remark that the bound is the smallest root for a nonmonotone distribution adds no further claim. The source's congestion interpretation and
alternative subsidy (its footnotes 25–26) are not stated. The proofs are this page's own.

## Depends on

- [Growth factor with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md)

## Proof depends on

- [Value function of a firm on the balanced growth path](value-function-of-a-firm-on-the-balanced-growth-path.md)

## Informally uses

- [Growth stops with a bounded productivity distribution, and stationary no-search states](growth-stops-with-a-bounded-or-thin-tailed-productivity-distribution.md): the no-growth bound.

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>, online Appendix G, equations (G1)–(G38) (copy pp.39–43).
