# Limits of uniform convergence for explaining deep-learning generalization

This node collects the construction of Nagarajan and Kolter showing that uniform convergence can fail to
explain generalization.

## Expansion

1. **Setting.** The [algorithm-dependent deviation](algorithm-dependent-uniform-deviation.md) uses one high-probability sample family for both the evaluation samples and the samples that produce learner outputs. The [Gaussian linear learning problem](one-step-gaussian-linear-learner.md) specifies the data and learner. For the separate ReLU task, the [sphere-swap identity](relu-task-sphere-swap-invariance.md) establishes the data law and the paired-sample symmetry. The two-layer ReLU training protocol and the observed test and paired-sample errors in Section 3.2 belong to the empirical account; the symmetry alone does not establish either error claim.
2. **Linear result.** The [Gaussian linear generalization bound](gaussian-linear-generalization-upper-bound.md) gives $\epsilon_{\mathrm{gen}}(m,\delta)\le\epsilon$ for $0\le\gamma\le1$ in the dimension regime of Theorem 3.1. The lower bound $\epsilon_{\mathrm{unif\text{-}alg}}(m,\delta)\ge1-\epsilon$ in that same regime still requires the noise-reflection argument: establish complete misclassification of the reflected sample with high probability, then show that every admissible sample family retains a witness pair with low population loss. The source also states $\epsilon_{\mathrm{unif\text{-}alg}}(m,\delta)\ge1-\epsilon_{\mathrm{gen}}(m,\delta)$ for every $\gamma\ge0$. That unrestricted-margin clause needs reconciliation with the same-loss definitions: at fixed dimension and sample size, a bounded sample family of mass at least $1-\delta$ gives uniform deviation tending to zero as $\gamma\to\infty$, and the diagonal generalization gap is bounded by that deviation.
3. **Scope.** The obstruction concerns two-sided bounds in the stated constructions. The ReLU observations are specific to the reported experiment; neither construction establishes a claim about all deep-learning settings.

## Depends on


- [Uniform convergence property and eps-representative samples](../pac-learning/agnostic-pac-learning-and-uniform-convergence/uniform-convergence-property-and-eps-representative-samples.md)
- [Algorithm-dependent two-sided uniform deviation](algorithm-dependent-uniform-deviation.md)
- [One-step Gaussian linear learning problem](one-step-gaussian-linear-learner.md)

## Proof depends on

- [Generalization upper bound for the Gaussian linear learner](gaussian-linear-generalization-upper-bound.md)
- [Sphere-swap invariance in the ReLU task](relu-task-sphere-swap-invariance.md)

## Sources

- Uniform convergence may be unable to explain generalization in deep learning (Nagarajan & Kolter, NeurIPS 2019; arXiv:1902.04742) — arXiv / NeurIPS: Definitions 3.1–3.3, the setup of Section 3.1 and Theorem 3.1; Section 3.2 for the network variant. <https://arxiv.org/abs/1902.04742>
