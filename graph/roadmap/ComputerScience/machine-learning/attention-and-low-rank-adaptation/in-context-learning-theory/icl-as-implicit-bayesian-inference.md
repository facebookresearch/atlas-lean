# In-context learning as implicit Bayesian inference over latent concepts

When pretraining text follows a mixture of hidden Markov models indexed by concepts $\theta \in \Theta$, the MAP prediction of the pretraining language model over a prompt converges to the Bayes-optimal prediction under $p_{\mathrm{prompt}}$.

Consider a pretraining language distribution $p$ defined as a mixture of hidden Markov models (HMMs) over latent concepts $\theta \in \Theta$ with prior $p(\theta)$, emitting tokens according to $p(\cdot \mid \theta)$. An in-context prompt $S_n$ consists of $n$ independent demonstrations $(x_1, y_1), \dots, (x_n, y_n)$ separated by a delimiter token $o^{\mathrm{delim}}$ and drawn from a fixed target concept $\theta^* \in \Theta$, followed by a test input $x_{\mathrm{test}}$.

Assume the Section 2.1 conditions of Xie et al. (ICLR 2022, Assumptions 1–5: delimiter-state transition bounds $c_1, \dots, c_4$, prompt-start total-variation distance below $\Delta / 4$, well-specification, and regularity), together with the **distinguishability condition** (Condition 1) that for every alternative concept $\theta \ne \theta^*$, the summed per-position KL divergence exceeds the start and delimiter mismatch errors, which depend on $\theta$:

$$
\sum_{j=1}^{k} \mathrm{KL}_j(\theta^* \,\|\, \theta) > \varepsilon_{\mathrm{start}}^{\theta} + \varepsilon_{\mathrm{delim}}^{\theta}.
$$

Then as the number of in-context demonstrations $n \to \infty$, the pretraining language model's MAP prediction converges to the Bayes-optimal prompt prediction (Xie et al., Theorem 1):

$$
\arg\max_{y} p(y \mid S_n, x_{\mathrm{test}}) \longrightarrow \arg\max_{y} p_{\mathrm{prompt}}(y \mid x_{\mathrm{test}}),
$$

achieving the optimal asymptotic $0$–$1$ prediction risk despite the distribution shift induced by concatenating independent demonstrations.

## Depends on

- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)

## Proof depends on


- [In-context learning prompt encoding and population risk](in-context-learning-prompt-and-risk.md)
- [Delimiter-state transition bounds survive conditioning on the observed prefix](icl-delimiter-state-transition-bounds.md)
- [Likelihood factorization for a delimiter-separated prompt](icl-delimited-prompt-likelihood.md)
- [A lower bound on the pretraining start law bounds the prompt-start KL cost](icl-prompt-start-kl-bound.md)
- [Demonstration KL divergence is the sum of expected tokenwise divergences](icl-tokenwise-kl-chain-rule.md)

## Expansion

1. **HMM log-likelihood ratio across boundaries.** The exact factorization and the conditional delimiter-state bounds supply the local identities and inequalities. Establish a finite-prompt upper bound that compares the full log-likelihood ratio, including the terminal delimiter and test prefix, to the sum of single-demonstration log-likelihood ratios. Justify the claimed per-demonstration delimiter cost $\varepsilon_{\mathrm{delim}}^\theta$ and control the first and last factors without treating the terminal delimiter probability as one.
2. **Law of large numbers and rejection of alternatives.** The start-distribution bound supplies the cost $\varepsilon_{\mathrm{start}}^\theta$, and the tokenwise chain rule identifies the summed KL signal. Establish the law-of-large-numbers step for the independent demonstration log-likelihood ratios, accounting for alternatives that assign zero likelihood to a possible demonstration. Combine it with a valid boundary estimate and the strict Condition 1 gap to prove that the full log-likelihood ratio against each alternative tends to $-\infty$ in probability.
3. **Posterior concentration and predictive consistency.** Specify the target equivalence class and the prior hypotheses under which the normalized posterior concentrates on that class in probability. Pointwise likelihood-ratio decay alone does not justify normalization over a general concept family; in particular, the target concept cannot be separated as a term with positive mass under a nonatomic prior. Justify agreement of the target-concept maximizer with the prompt Bayes label after conditioning on the test input, then show that the full posterior predictive maximizer inherits this agreement and attains the optimal asymptotic $0$–$1$ risk.

## Sources

- S. M. Xie, A. Raghunathan, P. Liang, and T. Ma, *An explanation of in-context learning as implicit Bayesian inference*, Tenth International Conference on Learning Representations (ICLR 2022), Section 2.1 (Assumptions 1–5), Condition 1, and Theorem 1. <https://openreview.net/forum?id=RdJVFCHjUMI>
