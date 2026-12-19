# Minimizers of the IPO loss

The identity preference optimization (IPO) objective rewards responses that are preferred to a draw from the behavior policy. Its maximizer also solves a different problem: matching the pairwise log-ratios of a policy to differences of mean preferences. The matching loss is a sum of squares.

When the behavior and reference policies have the same support, the result is about **policies**, not individual logit vectors. Changing every logit by the same amount leaves the policy unchanged. On the fixed support this is the only flat direction of the quadratic part of the loss.

## The common-support theorem

- [The IPO optimizer has zero root-finding loss](zero-loss.md)
- [The IPO loss in logit coordinates](loss-in-logits.md)
- [Convexity of the IPO loss in logits](convex-in-logits.md)
- [The flat directions of the IPO quadratic](flat-directions.md)
- [Constant shifts preserve the softmax policy](../../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/constant-shifts.md)
- [Continuity of the fixed-support softmax](softmax-continuous.md)
- [Surjectivity of the fixed-support softmax](softmax-surjective.md)
- [Lifting a local IPO minimum to logits](lift-local-minimum.md)
- [The unique local and global IPO minimizer](unique-minimizer.md)

## When an action is never sampled

Gheshlaghi Azar et al., Appendix A.2, consider a reference policy on three actions when only two actions are sampled. They express the loss as a multiple of a single squared log-ratio residual. The ratio of the two observed probabilities can be fixed without fixing the mass on the third action.

- [A family of IPO minimizers on three actions](three-action-minimizers.md)

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, Theorem 2 and its proof, and Appendix A.2.
