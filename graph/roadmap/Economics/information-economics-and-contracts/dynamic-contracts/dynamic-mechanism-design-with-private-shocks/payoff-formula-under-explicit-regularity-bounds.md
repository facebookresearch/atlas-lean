# Payoff formula of the dynamic irrelevance theorem under explicit regularity bounds

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), fix a direct mechanism $(x^T, a^T, p)$, and for an initial type $\varepsilon_0$ and a report $\hat\varepsilon_0$ consider the *masking continuation*. The agent reports $\varepsilon_1, \dots, \varepsilon_T$ truthfully and, after each history, takes an action $\hat a_t(\varepsilon^t, \hat\varepsilon_0, s^{t-1})$ with

$$
f_t\big(\hat\theta_t,\ a_t(\hat\varepsilon_0, \varepsilon_1, \dots, \varepsilon_t, s^{t-1})\big) = f_t\big(\theta_t,\ \hat a_t(\varepsilon^t, \hat\varepsilon_0, s^{t-1})\big),
$$

where $\hat\theta_t$ is the type the history $(\hat\varepsilon_0, \varepsilon_1, \dots, \varepsilon_t)$ would produce under the recommended actions, and $\theta_t$ is the true type under the actions actually taken. The signal then has the same distribution as under truthful play by type $\hat\varepsilon_0$. Assume:

1. the mechanism is incentive compatible (in the original model or in the benchmark case);
2. the masking actions exist for all $\varepsilon_0, \hat\varepsilon_0$; on the diagonal they are the recommended actions,

    $$
    \hat a_t(\varepsilon^t, \varepsilon_0, s^{t-1}) = a_t(\varepsilon^t, s^{t-1});
    $$

    and each $\hat a_t$ is differentiable in the true initial type $\varepsilon_0$, with $|\partial \hat a_t / \partial \varepsilon_0| \le K'$;

3. the orthogonalized payoff $u$ is continuously differentiable in $(\varepsilon_0, a_0, \dots, a_T)$, with $|u_{\varepsilon_0}| \le K$ and $|u_{a_t}| \le K$ for every $t$; for each $\varepsilon_0$ and $\hat\varepsilon_0$ the gross payoff under the masking continuation is a measurable function of $(\varepsilon_1, \dots, \varepsilon_T, s^T)$; and the expected gross payoff and the expected payment under every masking continuation are finite.

Then the equilibrium payoff $\Pi_0(\varepsilon_0) = \mathbb{E}[u - p \mid \varepsilon_0]$ satisfies, for every $\varepsilon_0 \in [0,1]$,

$$
\Pi_0(\varepsilon_0) = \Pi_0(0) + \int_0^{\varepsilon_0} \mathbb{E}_y\Big[\, u_{\varepsilon_0} + \sum_{t=0}^T u_{a_t}\, \frac{\partial \hat a_t}{\partial \varepsilon_0} \,\Big]\, dy ,
$$

where $\mathbb{E}_y$ is the expectation over $(\varepsilon_1, \dots, \varepsilon_T, s^T)$ under truthful and obedient play by initial type $y$, and the integrand is evaluated along that play with $\hat\varepsilon_0 = \varepsilon_0 = y$. The same formula holds in the original model and in the benchmark case, so for a fixed implemented decision–action rule $(x^T, a^T)$ incentive compatibility pins down the agent's expected payment given $\varepsilon_0$ up to a constant, whether or not $\varepsilon_1, \dots, \varepsilon_T$ are observed.

This page takes the bounds in assumptions 2 and 3 as hypotheses; the source's Proposition 1 obtains the regularity from its Assumption 0.

## Proof sketch

Let $U(\varepsilon_0, \hat\varepsilon_0)$ be the expected gross payoff of type $\varepsilon_0$ who reports $\hat\varepsilon_0$ and follows the masking continuation, and let $P(\hat\varepsilon_0)$ be the expected payment. Under masking, the decisions $x^T(\hat\varepsilon_0, \varepsilon_1, \dots, \varepsilon_T, s^T)$ and the joint law of $(\varepsilon_1, \dots, \varepsilon_T, s^T)$ are those of truthful play by $\hat\varepsilon_0$. The future shocks are independent of $\varepsilon_0$, and the signals have the masked distribution. So $P$ depends on $\hat\varepsilon_0$ alone, and $\varepsilon_0$ enters $U$ only through the integrand.

Incentive compatibility makes truthful reporting optimal against these deviations, and by the diagonal condition in assumption 2 the masking continuation with $\hat\varepsilon_0 = \varepsilon_0$ is truthful and obedient play, so

$$
\Pi_0(\varepsilon_0) = U(\varepsilon_0, \varepsilon_0) - P(\varepsilon_0) \ge U(\varepsilon_0, \hat\varepsilon_0) - P(\hat\varepsilon_0).
$$

Fix $\hat\varepsilon_0 = y$ with $0 < y < 1$. The expected payment does not depend on $\varepsilon_0$, and $U(\cdot, y)$ is the integral, against the fixed probability law of $(\varepsilon_1, \dots, \varepsilon_T, s^T)$ under truthful play by $y$, of the gross payoff along the masking continuation. For $\delta \ne 0$ small enough that $y + \delta \in [0,1]$, the difference quotient in $\varepsilon_0$ of that integrand at $y$ is measurable by assumption 3. By the mean value theorem and the bounds in assumptions 2 and 3 it is bounded by the constant $K + (T+1) K K'$, which is integrable for a probability measure. As $\delta \to 0$ it converges at every point to

$$
u_{\varepsilon_0} + \sum_t u_{a_t}\, \partial \hat a_t / \partial \varepsilon_0.
$$

[Dominated convergence along the punctured neighbourhood filter of $0$](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md), which is countably generated, therefore gives $\partial U / \partial \varepsilon_0$ at $\varepsilon_0 = y$ as the expectation in the formula. That holds for every interior $y$, and the resulting function of $y$ is bounded and measurable; the two endpoints form a null set, which the envelope step allows. The equilibrium payoff is [Lipschitz under the same bounds](equilibrium-payoff-is-lipschitz-under-explicit-bounds.md), so the [envelope step](equilibrium-payoff-is-the-integral-of-the-marginal-payoff.md), with $W = U - P$, gives the formula. The benchmark case is the same argument with the agent reporting only $\varepsilon_0$.

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)

## Proof depends on

- [The payoff increment from type zero is the integral of the diagonal marginal payoff](equilibrium-payoff-is-the-integral-of-the-marginal-payoff.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [The agent's equilibrium payoff is Lipschitz under explicit bounds](equilibrium-payoff-is-lipschitz-under-explicit-bounds.md)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 3.1 (the masking deviations, eq. (1), and the paragraph on their signal distribution, p. 116), Proposition 1 and its proof, and the paragraph after the proof on the independence of later shocks from $\varepsilon_0$ (pp. 117–118). This page is a restricted variant: it takes as hypotheses bounds that the source derives from its Assumption 0, and obtains the Lipschitz property of the equilibrium payoff from them as in the source's Lemma 3. This page states conditions for differentiating under the expectation as hypotheses (assumptions 2 and 3). It writes the expectation inside the integral, under truthful play by type $y$. Read in the published version (open access).
