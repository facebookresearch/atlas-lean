# Expected payments in the original model and the benchmark differ by a constant

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), fix a decision–action rule $(x^T, a^T)$ whose masking actions satisfy assumption 2 of [the payoff formula under explicit regularity bounds](payoff-formula-under-explicit-regularity-bounds.md), and suppose the orthogonalized payoff $u$ satisfies the conditions on $u$ in its assumption 3. Let $p$ be a payment rule that makes $(x^T, a^T, p)$ incentive compatible in the original model, and $p'$ a payment rule that makes $(x^T, a^T, p')$ incentive compatible in the benchmark case, each with *finite expected payments*: the expected payment under every masking continuation is finite. Then there is a constant $c \in \mathbb{R}$ with

$$
\mathbb{E}[\,p \mid \varepsilon_0\,] - \mathbb{E}[\,p' \mid \varepsilon_0\,] = c \qquad \text{for every } \varepsilon_0 \in [0,1],
$$

where both expectations are taken under truthful and obedient play by initial type $\varepsilon_0$.

## Proof sketch

Under truthful and obedient play by initial type $\varepsilon_0$, the shocks $\varepsilon_1, \dots, \varepsilon_T$, the actions, the signals and the decisions have the same joint distribution in the two models. The rule $(x^T, a^T)$ is the same, the later shocks are independent of $\varepsilon_0$ with the same law, and the signals depend only on types and actions. So the expected gross payoff $g(\varepsilon_0) = \mathbb{E}[u \mid \varepsilon_0]$ is the same in both models.

The masking actions are defined from $(x^T, a^T)$ and $f_t$ alone, so the integrand in the payoff formula does not depend on the payment rule. Applying the formula in each model gives $\Pi_0(\varepsilon_0) - \Pi_0(0) = \Pi_0'(\varepsilon_0) - \Pi_0'(0)$ for every $\varepsilon_0$. Since

$$
\mathbb{E}[p \mid \varepsilon_0] = g(\varepsilon_0) - \Pi_0(\varepsilon_0)
$$

and

$$
\mathbb{E}[p' \mid \varepsilon_0] = g(\varepsilon_0) - \Pi_0'(\varepsilon_0),
$$

the difference is the constant $c = \Pi_0'(0) - \Pi_0(0)$.

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)
- [Payoff formula of the dynamic irrelevance theorem under explicit regularity bounds](payoff-formula-under-explicit-regularity-bounds.md)

## Proof depends on

- [Payoff formula of the dynamic irrelevance theorem under explicit regularity bounds](payoff-formula-under-explicit-regularity-bounds.md)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 3.1, the discussion after the proof of Proposition 1 and Remark 1, p. 119. This page is a restricted variant: it assumes the masking, boundedness and finiteness conditions under which the payoff formula is stated here, while the source derives its Remark 1 from its Proposition 1. Read in the published version (open access).
