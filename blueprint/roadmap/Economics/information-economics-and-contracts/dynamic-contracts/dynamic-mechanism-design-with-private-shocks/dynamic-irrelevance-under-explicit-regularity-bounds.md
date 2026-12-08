# The dynamic irrelevance theorem under explicit regularity bounds

In [the orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md), fix a decision–action rule $(x^T, a^T)$ and an orthogonalized payoff $u$ satisfying the hypotheses of [the constant-difference result](expected-payments-differ-by-a-constant.md) on masking actions and on $u$. In either model, say a payment rule $p$ has *finite expected payments* if under $(x^T, a^T, p)$ the expected payment under every masking continuation is finite, and that it satisfies the *participation constraint* if the agent's equilibrium payoff satisfies $\Pi_0(\varepsilon_0) \ge 0$ for every $\varepsilon_0 \in [0,1]$. Call $p$ *admissible* in a model if it has finite expected payments, makes $(x^T, a^T, p)$ incentive compatible in that model and satisfies the participation constraint. The principal's *maximal revenue* from implementing $(x^T, a^T)$ in a model is the supremum of $\mathbb{E}[p]$ over the payment rules admissible there.

Suppose some payment rule with finite expected payments makes $(x^T, a^T)$ incentive compatible in the original model. Then:

1. if a payment rule $p$ is admissible in the benchmark case, there is a payment rule $\tilde p$ admissible in the original model with

    $$
    \mathbb{E}[\,\tilde p \mid \varepsilon_0\,] = \mathbb{E}[\,p \mid \varepsilon_0\,]
    $$

    for every $\varepsilon_0$;

2. the principal's maximal revenue from implementing $(x^T, a^T)$ is the same in the original model and in the benchmark case.

Expected payments are taken under truthful and obedient play.

## Proof sketch

For part 1, let $\hat p$ be a payment rule with finite expected payments that makes $(x^T, a^T)$ incentive compatible in the original model. The constant-difference result gives $c$ with

$$
\mathbb{E}[\hat p \mid \varepsilon_0] - \mathbb{E}[p \mid \varepsilon_0] = c
$$

for every $\varepsilon_0$. Put $\tilde p = \hat p - c$. Subtracting a constant changes no incentives, so $(x^T, a^T, \tilde p)$ is incentive compatible in the original model, and its expected payments are those of $\hat p$ minus $c$, hence finite. The expected gross payoff given $\varepsilon_0$ is the same in both models under truthful and obedient play, and the expected payments now agree. So the equilibrium payoff under $\tilde p$ equals that under $p$, which is nonnegative.

For part 2, a mechanism that is incentive compatible in the original model is incentive compatible in the benchmark case: the agent's strategies in the benchmark are the original strategies that report $\varepsilon_1, \dots, \varepsilon_T$ truthfully. Truthful and obedient play, and so the equilibrium payoff, is the same in both models, and the masking continuations and their expected payments are the same, so finite expected payments and participation carry over, and the original maximal revenue is at most the benchmark one. Part 1 gives the reverse inequality, because

$$
\mathbb{E}[\tilde p] = \int_0^1 \mathbb{E}[\tilde p \mid \varepsilon_0]\, d\varepsilon_0 = \mathbb{E}[p].
$$

## Depends on

- [The orthogonalized dynamic contracting model](orthogonalized-dynamic-contracting-model.md)
- [Expected payments in the original model and the benchmark differ by a constant](expected-payments-differ-by-a-constant.md)

## Proof depends on

- [Expected payments in the original model and the benchmark differ by a constant](expected-payments-differ-by-a-constant.md)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 3.2, the participation constraint (5) with footnote 11, Theorem 1 and its proof, pp. 119–120. This page is a restricted variant: it takes the supremum over payment rules with finite expected payments and assumes the masking and boundedness conditions of the payoff formula stated here, while the source's Theorem 1 rests on its Proposition 1, whose Lipschitz step comes from its Lemma 3. Read in the published version (open access).
