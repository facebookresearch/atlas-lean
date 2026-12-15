# The agent's equilibrium payoff is Lipschitz under explicit bounds

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), fix a direct mechanism $(x^T, a^T, p)$. For an initial type $\varepsilon_0$ and a report $\hat\varepsilon_0$, the *masking continuation* reports $\varepsilon_1, \dots, \varepsilon_T$ truthfully and, after each history, takes an action $\hat a_t(\varepsilon^t, \hat\varepsilon_0, s^{t-1})$ with

$$
f_t\big(\hat\theta_t,\ a_t(\hat\varepsilon_0, \varepsilon_1, \dots, \varepsilon_t, s^{t-1})\big) = f_t\big(\theta_t,\ \hat a_t(\varepsilon^t, \hat\varepsilon_0, s^{t-1})\big),
$$

where $\hat\theta_t$ is the type the history $(\hat\varepsilon_0, \varepsilon_1, \dots, \varepsilon_t)$ would produce under the recommended actions and $\theta_t$ is the true type under the actions actually taken. Assume:

1. the mechanism is incentive compatible (in the original model or in the benchmark case);
2. the masking actions exist for all $\varepsilon_0, \hat\varepsilon_0$; on the diagonal they are the recommended actions,

    $$
    \hat a_t(\varepsilon^t, \varepsilon_0, s^{t-1}) = a_t(\varepsilon^t, s^{t-1});
    $$

    and each $\hat a_t$ is differentiable in the true initial type $\varepsilon_0$, with $|\partial \hat a_t / \partial \varepsilon_0| \le K'$;

3. the orthogonalized payoff $u$ is continuously differentiable in $(\varepsilon_0, a_0, \dots, a_T)$, with $|u_{\varepsilon_0}| \le K$ and $|u_{a_t}| \le K$ for every $t$; for each $\varepsilon_0$ and $\hat\varepsilon_0$ the gross payoff under the masking continuation is a measurable function of $(\varepsilon_1, \dots, \varepsilon_T, s^T)$; and the expected gross payoff and the expected payment under every masking continuation are finite.

Then the equilibrium payoff $\Pi_0(\varepsilon_0) = \mathbb{E}[u - p \mid \varepsilon_0]$ is Lipschitz on $[0,1]$ with constant $K + (T+1) K K'$.

## Proof sketch

Let $U(\varepsilon_0, \hat\varepsilon_0)$ be the expected gross payoff of type $\varepsilon_0$ who reports $\hat\varepsilon_0$ and follows the masking continuation, and $P(\hat\varepsilon_0)$ the expected payment. Under masking, the signals have the distribution they have under truthful play by $\hat\varepsilon_0$, and the later shocks are independent of $\varepsilon_0$. So the joint law of $(\varepsilon_1, \dots, \varepsilon_T, s^T)$, and with it the decisions and the payment, are those of truthful play by $\hat\varepsilon_0$, and $P$ depends on $\hat\varepsilon_0$ alone.

By the diagonal condition,

$$
\Pi_0(\varepsilon_0) = U(\varepsilon_0, \varepsilon_0) - P(\varepsilon_0).
$$

Incentive compatibility gives

$$
\Pi_0(\hat\varepsilon_0) \ge U(\hat\varepsilon_0, \varepsilon_0) - P(\varepsilon_0),
$$

so

$$
\Pi_0(\varepsilon_0) - \Pi_0(\hat\varepsilon_0) \le U(\varepsilon_0, \varepsilon_0) - U(\hat\varepsilon_0, \varepsilon_0) .
$$

Both terms on the right integrate against the same law, that of truthful play by $\varepsilon_0$. Pointwise, the integrand is differentiable in the true initial type, with derivative

$$
u_{\varepsilon_0} + \sum_t u_{a_t}\, \partial \hat a_t / \partial \varepsilon_0,
$$

which is bounded in absolute value by $M = K + (T+1) K K'$. By the mean value theorem the two integrands differ by at most $M |\varepsilon_0 - \hat\varepsilon_0|$, and so do their integrals. Exchanging the roles of $\varepsilon_0$ and $\hat\varepsilon_0$ gives

$$
|\Pi_0(\varepsilon_0) - \Pi_0(\hat\varepsilon_0)| \le M |\varepsilon_0 - \hat\varepsilon_0|.
$$

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)

## Proof depends on

None: the proof uses only the mean value theorem.

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Appendix A, Lemma 3 and its proof (pp. 132–134), in particular the comparison (18) with a type that reports another type and masks, and the bound on the difference of gross payoffs through the derivatives in the initial type; the masking continuation is eq. (1), p. 116. This page is a restricted variant: it takes as hypotheses the bounds on the derivatives of the orthogonalized payoff and of the masking actions in the initial type, which the source derives from its Assumption 0, and the existence of the masking actions. Read in the published version (open access).
