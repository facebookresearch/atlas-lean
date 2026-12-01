# Post-double-selection inference

In the partially linear model $y = d\alpha_0 + g(z) + \zeta$, $d = m(z) + v$, with many candidate controls $x = P(z)$, the post-double-selection estimator regresses $y$ on $d$ and the union of the controls selected for predicting $d$ and those selected for predicting $y$.

## Idea

Selecting controls by their relevance for the outcome alone can drop a confounder that matters mostly for the treatment, and the resulting omitted-variable bias invalidates the usual standard errors. Selecting also for the treatment equation restores the orthogonality that makes small selection mistakes harmless to first order; the source shows that, under approximate sparsity and conditions on sparse eigenvalues and moments, the estimator is root-$n$ consistent and asymptotically normal uniformly over a large class of data-generating processes.

## Statements

- [Partially linear model and the post-double-selection estimator](partially-linear-model-and-post-double-selection.md)

## Sources

- A. Belloni, V. Chernozhukov and C. Hansen, "Inference on treatment effects after selection among high-dimensional controls", *Review of Economic Studies* 81(2):608–650, 2014, <https://doi.org/10.1093/restud/rdt044>, Sections 2–3.
