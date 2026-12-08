# Expected revenue under Bertrand resale is expected virtual surplus

In the model of auctions with unknown resale, take the Bertrand resale procedure and write it as $v_i(x;\theta) = \sum_j v_{ij}(\theta)\, x_j$ with $v_{ii}(\theta) = \max\{\theta_i, \theta_{(2)}\}$ and $v_{ij}(\theta) = \max\{0, \theta_i - \theta_{(2)}\}$ for $j \neq i$; let $v'_{ij}(\theta)$ be the derivative of $v_{ij}(\theta)$ in $\theta_i$, which exists whenever $\theta_i$ ties no other value, and $v'_i(x;\theta) = \sum_j v'_{ij}(\theta)\, x_j$. Let $(\chi, \psi)$ be a direct auction, with measurable allocation rule $\chi : [0,1]^n \to X$ and measurable payments $\psi$ with each $\psi_i$ integrable, that is incentive compatible: for all $i$ and all $\theta_i, \hat\theta_i \in [0,1]$,

$$U_i(\theta_i) = \mathbb{E}_{\tilde\theta_{-i}}\big[v_i(\chi(\theta_i, \tilde\theta_{-i}); \theta_i, \tilde\theta_{-i}) - \psi_i(\theta_i, \tilde\theta_{-i})\big] \;\ge\; \mathbb{E}_{\tilde\theta_{-i}}\big[v_i(\chi(\hat\theta_i, \tilde\theta_{-i}); \theta_i, \tilde\theta_{-i}) - \psi_i(\hat\theta_i, \tilde\theta_{-i})\big].$$

Then each $U_i$ is absolutely continuous on $[0,1]$, with

$$U_i(\theta_i) = U_i(0) + \int_0^{\theta_i} \mathbb{E}_{\tilde\theta_{-i}}\big[v'_i(\chi(s, \tilde\theta_{-i}); s, \tilde\theta_{-i})\big]\, ds \quad \text{for every } \theta_i \in [0,1],$$

and the expected revenue is

$$\mathbb{E}_{\tilde\theta}\Big[\sum_i \psi_i(\tilde\theta)\Big] = \mathbb{E}_{\tilde\theta}\Big[\sum_i v_i(\chi(\tilde\theta); \tilde\theta) - \sum_i \frac{1 - F_i(\tilde\theta_i)}{f_i(\tilde\theta_i)}\, v'_i(\chi(\tilde\theta); \tilde\theta)\Big] - \sum_i U_i(0).$$

If moreover $U_i(0) \ge 0$ for every $i$ (participation of type $0$: the source's participation constraint at $\theta_i = 0$ implies it, since resale payoffs are nonnegative), the expected revenue is at most the expected virtual surplus, the first term on the right.

## Proof sketch

Fix $i$, a value profile $\theta_{-i}$ of the others and an allocation $x$, and let $m_1 \ge m_2$ be the two highest values among $\theta_{-i}$ (with $m_2 = 0$ when $n = 2$). As a function of $t = \theta_i$, $v_i(x; t, \theta_{-i})$ is continuous and piecewise linear: it equals $m_2 x_i$ for $t \le m_2$, $t x_i$ for $m_2 \le t \le m_1$, and $t x_i + (t - m_1)\sum_{j \neq i} x_j$ for $t \ge m_1$, with slope $v'_i(x; t, \theta_{-i}) \in [0, \sum_j x_j] \subseteq [0, 1]$ away from $m_1, m_2$. So it is $1$-Lipschitz in $t$, and differentiable except at the ties $t \in \{m_1, m_2\}$. Put

$$
f(\hat\theta_i, t) = \mathbb{E}_{\tilde\theta_{-i}}[v_i(\chi(\hat\theta_i, \tilde\theta_{-i}); t, \tilde\theta_{-i})] - \mathbb{E}_{\tilde\theta_{-i}}[\psi_i(\hat\theta_i, \tilde\theta_{-i})]
$$

. Then $f(\hat\theta_i, \cdot)$ is $1$-Lipschitz, hence absolutely continuous, and it is differentiable at every $t \in [0,1]$ (one-sided at the endpoints) with derivative

$$
\mathbb{E}[v'_i(\chi(\hat\theta_i, \tilde\theta_{-i}); t, \tilde\theta_{-i})]
$$

: the difference quotients of the integrand are bounded by $1$ and converge for almost every $\theta_{-i}$, since the others' values have densities and so tie $t$ with probability zero, and dominated convergence along $h \to 0$ applies. By incentive compatibility $U_i(t) = \sup_{\hat\theta_i} f(\hat\theta_i, t) = f(t, t)$, which is finite, and the truthful report $\hat\theta_i = t$ is a maximizer at every $t$. The integral envelope formula, with the integrable bound $b \equiv 1$ and the selection $x^*(s) = s$, gives the formula for $U_i$. Then

$$
\mathbb{E}_{\tilde\theta_{-i}}[\psi_i(\theta_i, \tilde\theta_{-i})] = \mathbb{E}_{\tilde\theta_{-i}}[v_i(\chi(\theta_i, \tilde\theta_{-i}); \theta_i, \tilde\theta_{-i})] - U_i(\theta_i)
$$

; taking expectations over $\theta_i$ and exchanging the order of integration in $\int_0^1 \int_0^{\theta_i} g(s)\, ds\, f_i(\theta_i)\, d\theta_i$ $= \int_0^1 g(s)\,(1 - F_i(s))\, ds$, for the bounded measurable $g(s)$ $= \mathbb{E}[v'_i(\chi(s, \tilde\theta_{-i}); s, \tilde\theta_{-i})]$, and writing $1 - F_i(s) = \frac{1 - F_i(s)}{f_i(s)} f_i(s)$, gives the revenue formula after summing over $i$.

## Depends on

- [Auctions with unknown resale and the robust revenue problem](auctions-with-unknown-resale-and-the-robust-revenue-problem.md)

## Proof depends on

- [Integral envelope formula under an integrable bound](../../../../Analysis/real-functions/differential-calculus/envelope-theorems-for-arbitrary-choice-sets/integral-envelope-formula-under-an-integrable-bound.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Sources

- Gabriel Carroll and Ilya Segal, "Robustly Optimal Auctions with Unknown Resale Opportunities", Review of Economic Studies 86(4) (2019), 1527–1555, doi:10.1093/restud/rdy041 (advance article 2018), Section 4.2, formulas (9)–(12) and footnote 13, with the decomposition $v_i = \sum_j v_{ij} x_j$ from Appendix E.
