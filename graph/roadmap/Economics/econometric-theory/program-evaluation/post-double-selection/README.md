# Post-double-selection inference

In the partially linear model $y = d\alpha_0 + g(z) + \zeta$, $d = m(z) + v$, with many candidate controls $x = P(z)$, the post-double-selection estimator regresses $y$ on $d$ and the union of the controls selected for predicting $d$ and those selected for predicting $y$.

## Idea

Selecting controls only by their relevance for the outcome can drop a confounder that matters mostly for the treatment. Selecting also for the treatment equation is meant to guard against this; the source studies the uniform asymptotic normality of the estimator under approximate sparsity, a result not stated here.

## Statements

- [Partially linear model and the post-double-selection estimator](partially-linear-model-and-post-double-selection.md)

## Sources

- A. Belloni, V. Chernozhukov and C. Hansen, "Inference on treatment effects after selection among high-dimensional controls", *Review of Economic Studies* 81(2):608–650, 2014, <https://doi.org/10.1093/restud/rdt044>, Sections 2–3.
