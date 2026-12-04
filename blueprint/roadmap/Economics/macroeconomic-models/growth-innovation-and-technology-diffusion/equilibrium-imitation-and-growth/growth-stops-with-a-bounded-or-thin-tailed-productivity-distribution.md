# Growth stops with a bounded or thin-tailed productivity distribution

In the [imitation economy](imitation-economy-with-heterogeneous-firms.md), with a production tax $\tau \in [0, 1)$ and a search subsidy
$\varsigma \in [0, 1 - \tau)$ as in [growth factor with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md)
($\tau = \varsigma = 0$ is the baseline), write $g_t = m_{t+1}/m_t$ and

$$\kappa = \frac{1}{\beta} - \frac{\varsigma(1 - \beta)}{\beta(1 - \tau)} = 1 + \Bigl(\frac{1}{\beta} - 1\Bigr)\frac{1 - \tau - \varsigma}{1 - \tau} > 1 .$$

1. If $F_0$ has bounded support, $z_{\max} = \max\operatorname{supp}F_0 < \infty$, then in every competitive equilibrium $g_t \to 1$.

2. Consider a state with minimum of support $m$ at which no firm ever searches again, so that output is constant and the consumer's
    condition gives $1 + r = 1/\beta$. The stationary values $V(z) = (1 - \tau)z/(1 - \beta)$ of producing forever satisfy the firm's Bellman equation, with
    $m_{t+1} = m$, if and only if

    $$\frac{\mathbb{E}[z \mid z > m]}{m} \le \kappa .$$

3. If $\mathbb{E}[z \mid z > m]/m \to 1$ as $m \to \infty$, the condition of part 2 holds for every sufficiently large $m$. If instead
    $1 - F_0(z) \sim cz^{-\alpha}$ with $\alpha > 1$ and $\alpha/(\alpha - 1) > \kappa$, it fails for every sufficiently large $m$; with $\tau = \varsigma = 0$ the
    last inequality reads $\beta > (\alpha - 1)/\alpha$.

*Proof.* Part 1: the truncation law of motion makes $m_{t+1} \ge m_t$, and $m_t \le z_{\max}$ because $m_t$ is the minimum of the support of
$F_t \subseteq \operatorname{supp}F_0$. So $m_t$ is nondecreasing and bounded and converges to some $m_\infty \in [m_0, z_{\max}]$ with $m_\infty > 0$, hence
$g_t = m_{t+1}/m_t \to 1$.

Part 2: with $1/(1 + r) = \beta$, producing forever is worth $(1 - \tau)z\sum_s\beta^s = (1 - \tau)z/(1 - \beta)$. Searching now is worth

$$\varsigma z + \beta\,\mathbb{E}[V(z') \mid z' > m] = \varsigma z + \beta(1 - \tau)\mathbb{E}[z' \mid z' > m]/(1 - \beta).$$

$V$ satisfies the Bellman equation
exactly when the production branch attains the maximum for every $z \ge m$. The difference between the two branches,

$$z\bigl((1 - \tau)/(1 - \beta) - \varsigma\bigr) - \beta(1 - \tau)\mathbb{E}[z' \mid z' > m]/(1 - \beta),$$

is increasing in $z$ because $\varsigma < 1 - \tau < (1 - \tau)/(1 - \beta)$, so it
suffices that it be nonnegative at $z = m$. Dividing by $m(1 - \tau)\beta/(1 - \beta)$, that is

$$\mathbb{E}[z' \mid z' > m]/m \le \bigl(1 - \varsigma(1 - \beta)/(1 - \tau)\bigr)/\beta = \kappa.$$

The two forms of $\kappa$ agree, and $\kappa > 1$ because $\varsigma < 1 - \tau$ and $\beta < 1$.

Part 3: the first claim holds because the limit $1$ is below $\kappa$. For the second, the limit of $\mathbb{E}[z \mid z > m]/m$ is $\alpha/(\alpha - 1)$ by
[Pareto limit of truncated productivity distributions](pareto-limit-of-truncated-productivity-distributions.md), part 2, and it exceeds $\kappa$. With
$\tau = \varsigma = 0$, $\kappa = 1/\beta$. $\square$

The source states these facts in its Proposition 2 and proves them in Appendix F, Section E: part 2 is its inequality (F47), written with the
normalized value function, and its bound (F48)–(F49). The following claims of the source are held and not stated here: that $g_t \ge \underline g > 1$ for all $t$ implies that $F_0$ is a power law; that an
equilibrium exists in which $g_t \to g(\alpha)$; that with unbounded thin-tailed support growth stops in every equilibrium; and Appendix H's statement
that the computed path converges to the balanced growth path. The proofs on this page are its own.

## Depends on

- [Imitation economy with heterogeneous firms](imitation-economy-with-heterogeneous-firms.md)
- [Growth factor with production taxes and search subsidies](growth-factor-with-production-taxes-and-search-subsidies.md)

## Proof depends on

- [Pareto limit of truncated productivity distributions](pareto-limit-of-truncated-productivity-distributions.md)

## Sources

- J. Perla and C. Tonetti, "Equilibrium imitation and growth", *Journal of Political Economy* 122(1):52–76, 2014, <https://doi.org/10.1086/674362>:
    - Section II.F, Proposition 2 and the discussion after it (copy pp.15–16);
    - online Appendix F, Section E, equations (F46)–(F49) and footnotes 23–24 (copy pp.37–38);
    - online Appendix H, Section D (copy pp.47–48).
