# Agnostic PAC learnability for a general loss

The class `C` is
learnable over `𝒟` when for every accuracy `ε` and confidence `δ` in `(0, 1)`
some sample size admits an `(ε, δ)`-learner. This mirrors `IsPACLearnable`:
one learner per accuracy, confidence, and sample size, not one algorithm
uniform over all larger sample sizes. Here `agnostic` means competing with
the infimum risk over `C` without a realizability assumption, while the
distribution family remains explicit. The finite-risk convention from
`IsAgnosticPACLearnerFor` applies. The output is representation-independent
and may leave `C`; proper learning is recovered by taking hypotheses in the
subtype of `C`, restricting the loss, and using the universal class there.
