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

## Expansion

A complete expansion formalizes the posterior-concentration proof of Xie et al. (2022):

1. **HMM log-likelihood ratio decomposition across prompt boundaries.** Factor $p(S_n \mid \theta) / p(S_n \mid \theta^*)$ across the $n$ concatenated demonstrations and bound the boundary discrepancy introduced by delimiter resets via $\varepsilon_{\mathrm{start}}$ and $\varepsilon_{\mathrm{delim}}$ (Assumptions 1–3).
2. **Law of large numbers for per-demonstration log-likelihood ratios.** Show that under the Condition 1 KL distinguishability gap exceeding $\varepsilon_{\mathrm{start}} + \varepsilon_{\mathrm{delim}}$, the log-likelihood ratio against every distinguishable $\theta \ne \theta^*$ diverges to $-\infty$ in probability as $n \to \infty$.
3. **Posterior collapse and predictive consistency (Theorem 1).** Deduce that the posterior mass $p(\theta \mid S_n, x_{\mathrm{test}})$ concentrates on the equivalence class of $\theta^*$ in probability, yielding consistency of the maximizing label $\arg\max_y p(y \mid S_n, x_{\mathrm{test}})$.

## Sources

- S. M. Xie, A. Raghunathan, P. Liang, and T. Ma, *An explanation of in-context learning as implicit Bayesian inference*, Tenth International Conference on Learning Representations (ICLR 2022), Section 2.1 (Assumptions 1–5), Condition 1, and Theorem 1. <https://openreview.net/forum?id=RdJVFCHjUMI>
