# Riskiness satisfies duality with a weak comparison of riskiness

*Setting.* Agents, gambles, acceptance, "uniformly no less risk-averse" and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md).

**Proposition.** Let $i$ and $j$ be agents with $i$ uniformly no less risk-averse than $j$, and let $g$ and $h$ be gambles with $R(g) \ge R(h)$. If $i$ accepts $g$ at some wealth $w$, then $j$ accepts $h$ at every wealth.

In particular, $R$ satisfies the duality axiom of the riskiness index page with its hypothesis $Q(g) > Q(h)$ weakened to $R(g) \ge R(h)$, and with $i \rhd j$ weakened to "uniformly no less risk-averse".

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

- [Comparative risk aversion through Arrow–Pratt coefficients](comparative-risk-aversion-by-arrow-pratt-coefficients.md)
- [Riskiness is the reciprocal of the indifferent CARA coefficient](riskiness-is-reciprocal-of-indifferent-cara-coefficient.md)
- [CARA utility has constant absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion-cara-utility.md)

Proof. Write $\rho_k$ for the Arrow–Pratt coefficient of agent $k$.

1. By statement 2 of the comparative page, $\rho_i(w_1) \ge \rho_j(w_2)$ for all $w_1, w_2$, so $c = \inf_w \rho_i(w)$ is finite and $c \ge \rho_j(w)$ for every $w$. Since $u_j'' \le 0$ and $u_j' > 0$, $\rho_j \ge 0$; and $\rho_j$ is not identically $0$, since otherwise $u_j$ would be affine, not strictly concave. So $c > 0$, and the CARA utility $v(x) = -e^{-cx}$ is an agent, with Arrow–Pratt coefficient constantly $c$.
2. $\rho_i(w) \ge c$ for every $w$, so by statement 1 of the comparative page $i$ is no less risk-averse than $v$: at every wealth, $v$ accepts every gamble $i$ accepts. Hence $v$ accepts $g$ at $w$, and by the CARA page $c < 1/R(g)$ (at $c \ge 1/R(g)$ a CARA agent with coefficient $c$ is indifferent or rejects).
3. $R(h) \le R(g)$ gives $c < 1/R(g) \le 1/R(h)$, so by the CARA page $v$ accepts $h$, at every wealth.
4. $c \ge \rho_j(w)$ for every $w$, so by statement 1 $v$ is no less risk-averse than $j$: at every wealth, $j$ accepts every gamble $v$ accepts. Hence $j$ accepts $h$ at every wealth.

The source's proof of Theorem A (Section X.D) shows duality of $R$ through the infimum and supremum of the Arrow–Pratt coefficients and comparisons of utilities with CARA utilities; this page states and proves the weak form, which the source's argument also gives and which its essentiality examples in Section X.N use.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section III (the duality axiom), Section IV.A (statements (4.1.1) and (4.1.2)), and the proof of Theorem A in Section X.D, pp. 830–831.
