# Conditional KL identity when the signal is independent of the Gaussian rows

Let $P$ be a probability law of $(S,W,X)$, where $S$ is on the unit sphere in $\mathbb R^d$, $W$ is countable with measurable singletons, and $X$ is an array of $m$ Euclidean rows. Write $\gamma_m$ for the law of $m$ independent standard Gaussian rows. Suppose the $(S,X)$ marginal of $P$ is $\nu\otimes\gamma_m$ for a probability law $\nu$ of $S$. The joint law of $(S,W,X)$ need not be a product law.

Form $I_P(X;W\mid S)$ in the order $(S,X,W)$: it is the extended nonnegative KL divergence from the law of $(S,X,W)$ to its signal marginal composed with the product of the row and message marginal kernels given $S$. Then

$$I_P(X;W\mid S)=\operatorname{KL}\bigl(P\,\Vert\, P_{S,W}\otimes\gamma_m\bigr),$$

where the right-hand side is in the order $(S,W,X)$. This is an equality of extended nonnegative divergences; no finite-entropy assumption is needed for the identity.

## Depends on

- [Conditional information from marginal kernels](conditional-information-from-marginal-kernels.md)
- [Noiseless Gaussian row and label density models](gaussian-projection-density-model.md)

## Proof outline

The row marginal of the conditional kernel given $S$ disintegrates the $(S,X)$ law. As this law is $\nu\otimes\gamma_m$, uniqueness of disintegration identifies that marginal kernel with the constant kernel $\gamma_m$ for $\nu$-almost every signal. The signal marginal composed with the signal–message kernel is $P_{S,W}$. Replacing only the row kernel by the constant kernel therefore gives $P_{S,W}\otimes\gamma_m$ after reordering the coordinates. The joint law and its reference are reordered by the same measurable equivalence, which preserves KL divergence. The argument does not identify the two reference measures without the independent signal–row marginal.

## Sources

- [Fixed-release Lean identity](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/ConditionalInfo.lean#L265-L285), `rowInformation_eq_sourceConditionalInformation`.
- [Application in the named density proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianReplacement/ConditionalInfo.lean#L348-L349). The [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianReplacement.json) names `actualRowSourceMain`, which uses this identity with the Gaussian row law. The [recorded comparator and kernel checks](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) cover the named theorem; the identity is not a separate comparator theorem.
- [Pinned conditional-information definition](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianReplacement.lean#L96-L103).
