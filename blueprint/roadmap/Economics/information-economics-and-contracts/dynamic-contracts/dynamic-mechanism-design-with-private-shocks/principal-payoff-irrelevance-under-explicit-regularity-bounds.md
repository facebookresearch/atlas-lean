# The principal's maximal payoff is the same as in the benchmark under explicit regularity bounds

In the setting of [the dynamic irrelevance theorem under explicit regularity bounds](dynamic-irrelevance-under-explicit-regularity-bounds.md), fix the decision–action rule $(x^T, a^T)$ and suppose some payment rule with finite expected payments makes it incentive compatible in the original model. Let the principal's payoff be *affine in the payment*: $b + c\,p$, where $c \in \mathbb{R}$ and $b$ is a function of $(\varepsilon^T, a^T, s^T, x^T)$; suppose that $b$ and the agent's gross payoff $u$ have finite expected absolute values under truthful and obedient play. In each model, the principal's *maximal payoff* from implementing $(x^T, a^T)$ is the supremum of $\mathbb{E}[b + c\,p]$ over the payment rules admissible in that model. Then the principal's maximal payoff is the same in the original model and in the benchmark case.

## Proof sketch

Under truthful and obedient play the joint law of $(\varepsilon^T, a^T, s^T, x^T)$ is the same in the two models and does not depend on the payment rule, so $\mathbb{E}[b]$ is a common constant. Each admissible payment rule has a finite expected payment, because

$$
\mathbb{E}[p \mid \varepsilon_0] = \mathbb{E}[u \mid \varepsilon_0] - \Pi_0(\varepsilon_0),
$$

where the first term is integrable in $\varepsilon_0$ and $\Pi_0$ is [Lipschitz](equilibrium-payoff-is-lipschitz-under-explicit-bounds.md), hence bounded on $[0,1]$; so $\mathbb{E}[b + c\,p] = \mathbb{E}[b] + c\,\mathbb{E}[p]$. It remains to compare the sets of expected payments $\mathbb{E}[p]$ over the admissible payment rules of the two models. A rule admissible in the original model is admissible in the benchmark case: incentive compatibility, finite expected payments and participation carry over, as in part 2 of the theorem. Conversely, part 1 of the theorem turns each rule admissible in the benchmark case into one admissible in the original model with the same expected payment given each $\varepsilon_0$, and hence the same $\mathbb{E}[p]$. So the two sets of values of $\mathbb{E}[p]$ coincide, and so do the suprema of $\mathbb{E}[b] + c\,\mathbb{E}[p]$, whatever the sign of $c$.

## Depends on

- [The dynamic irrelevance theorem under explicit regularity bounds](dynamic-irrelevance-under-explicit-regularity-bounds.md)

## Proof depends on

- [The dynamic irrelevance theorem under explicit regularity bounds](dynamic-irrelevance-under-explicit-regularity-bounds.md)
- [The agent's equilibrium payoff is Lipschitz under explicit bounds](equilibrium-payoff-is-lipschitz-under-explicit-bounds.md)

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 3.2, Remark 2 and the paragraph before it, p. 120. This page is a restricted variant: it takes the supremum over payment rules with finite expected payments and rests on the restricted Theorem 1 stated here, while the source's Remark 2 follows from its Theorem 1. Read in the published version (open access).
