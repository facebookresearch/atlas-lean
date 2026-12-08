# Albert–Anderson criterion for finite logistic-loss minimizers

For a full-rank binary dataset in $\mathbb{R}^d$, the empirical logistic loss attains a finite minimizer if and only if the data have strict overlap, in which case the minimizer is unique.

Let $d \ge 1$ and $n \ge 1$, and let $S = \{(x_i, y_i)\}_{i=1}^n \subset \mathbb{R}^d \times \{-1, +1\}$ satisfy $\operatorname{span}\{x_1, \dots, x_n\} = \mathbb{R}^d$. Consider the empirical logistic loss

$$
\mathcal{L}(w) = \sum_{i=1}^{n} \log\bigl(1 + e^{-y_i \langle w, x_i \rangle}\bigr), \qquad w \in \mathbb{R}^d.
$$

Then the following statements are equivalent:

1. $\mathcal{L}$ attains a global minimum at some finite $w^* \in \mathbb{R}^d$;
2. $\mathcal{L}$ is coercive: $\mathcal{L}(w) \to +\infty$ as $\|w\|_2 \to +\infty$;
3. the dataset $S$ has **strict overlap** (no $w \in \mathbb{R}^d \setminus \{0\}$ satisfies $y_i \langle w, x_i \rangle \ge 0$ for all $i$).

Whenever these equivalent conditions hold, the Hessian

$$
\nabla^2 \mathcal{L}(w) = \sum_{i=1}^{n} \sigma(y_i \langle w, x_i \rangle) \sigma(-y_i \langle w, x_i \rangle) x_i x_i^\top
$$

is strictly positive definite everywhere (since $\sigma(z) = (1 + e^{-z})^{-1} \in (0, 1)$ and $\operatorname{span}\{x_i\} = \mathbb{R}^d$), so the finite minimizer $w^*$ is unique. Conversely, under both complete separation and quasi-complete separation, if $w_0 \ne 0$ satisfies $y_i \langle w_0, x_i \rangle \ge 0$ for all $i$ with strict inequality for at least one index, then $c \mapsto \mathcal{L}(w + c w_0)$ is strictly decreasing for every $w \in \mathbb{R}^d$, so no finite minimizer exists.

## Depends on

- [Convexity of the softplus function](../../../supervised-learning/logistic-regression-and-support-vector-machines/convex-on-log-one-add-exp.md)
- [Derivative of the softplus function](../../../supervised-learning/logistic-regression-and-support-vector-machines/has-deriv-at-log-one-add-exp.md)
- [Negative log-likelihood of logistic regression](../../../supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md)
- [Logistic regression is a convex problem](../../../supervised-learning/logistic-regression-and-support-vector-machines/convex-on-logistic-nll.md)
- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)

## Proof depends on

- [Convexity of the softplus function](../../../supervised-learning/logistic-regression-and-support-vector-machines/convex-on-log-one-add-exp.md)
- [Derivative of the softplus function](../../../supervised-learning/logistic-regression-and-support-vector-machines/has-deriv-at-log-one-add-exp.md)
- [Negative log-likelihood of logistic regression](../../../supervised-learning/logistic-regression-and-support-vector-machines/logistic-nll.md)
- [Logistic regression is a convex problem](../../../supervised-learning/logistic-regression-and-support-vector-machines/convex-on-logistic-nll.md)
- [Logistic loss has no minimizer on separable data](../logistic-loss-has-no-minimizer-on-separable-data.md)
- [Separability, quasi-separation, and strict overlap for binary data](linear-separability-and-strict-overlap.md)

## Sources

- A. Albert and J. A. Anderson, *On the existence of maximum likelihood estimates in logistic regression models*, Biometrika 71(1) (1984), 1–10, Theorems 1, 2, and 3. <https://doi.org/10.1093/biomet/71.1.1>
