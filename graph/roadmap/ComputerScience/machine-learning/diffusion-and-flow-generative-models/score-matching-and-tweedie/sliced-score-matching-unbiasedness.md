# Unbiasedness of sliced score matching

Projecting the score vector onto random directions $v$ with $\mathbb{E}[v v^\top] = I_d$ replaces the full $d$-dimensional divergence $\nabla \cdot s_\theta$ by the scalar directional derivative $v^\top \nabla s_\theta(x) v$ without bias.

Let $d \ge 1$, let $p$ be a strictly positive $C^1$ probability density on $\mathbb{R}^d$, let $s_\theta : \mathbb{R}^d \to \mathbb{R}^d$ be $C^1$ satisfying Hyvärinen's score-matching regularity and vanishing-boundary-flux hypotheses together with $\partial_{x_j} (s_\theta)_i \in L^1(p)$ for all $1 \le i, j \le d$, and let $p_v$ be a projection distribution on $\mathbb{R}^d$ satisfying $\mathbb{E}_{v \sim p_v}[v v^\top] = I_d$ and $\mathbb{E}_{v \sim p_v}[\|v\|_2^2] < \infty$ (for example, $v \sim \mathcal{N}(0, I_d)$ or Rademacher $v \sim \operatorname{Unif}(\{\pm 1\}^d)$).

Define the **sliced score matching (SSM)** objective

$$
J_{\mathrm{SSM}}(\theta) = \mathbb{E}_{x \sim p,\, v \sim p_v} \left[ v^\top \nabla s_\theta(x) v + \frac{1}{2} \bigl(v^\top s_\theta(x)\bigr)^2 \right],
$$

where $\nabla s_\theta(x) \in \mathbb{R}^{d \times d}$ is the Jacobian matrix of $s_\theta$.

Then $J_{\mathrm{SSM}}$ equals the implicit score matching objective identically, and hence differs from explicit score matching only by $C_p$:

$$
J_{\mathrm{SSM}}(\theta) = J_{\mathrm{ISM}}(\theta) = J_{\mathrm{ESM}}(\theta) - C_p.
$$

Taking the expectation over $v$ first via Fubini's theorem (justified by $\partial_{x_j}(s_\theta)_i \in L^1(p)$ and $s_\theta \in L^2(p)$) gives $\mathbb{E}_v[v^\top \nabla s_\theta v] = \mathrm{tr}(\nabla s_\theta)$, i.e. $\nabla \cdot s_\theta$, and $\mathbb{E}_v[(v^\top s_\theta(x))^2] = \|s_\theta(x)\|_2^2$, reducing per-sample trace cost from $O(d)$ reverse-mode passes to $O(1)$ vector-Jacobian products.

## Depends on

- [Divergence is the trace of the Jacobian](../divergence-eq-trace-jacobian.md)
- [Explicit and implicit score matching objectives](explicit-and-implicit-score-matching-objectives.md)
- [Hyvärinen's integration-by-parts score matching equivalence](hyvarinen-score-matching-equivalence.md)

## Proof depends on

- [Divergence is the trace of the Jacobian](../divergence-eq-trace-jacobian.md)
- [Explicit and implicit score matching objectives](explicit-and-implicit-score-matching-objectives.md)
- [Hyvärinen's integration-by-parts score matching equivalence](hyvarinen-score-matching-equivalence.md)

## Sources

- Y. Song, S. Garg, J. Shi, and S. Ermon, *Sliced score matching: a scalable approach to density and score estimation*, Proceedings of the 35th Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, 574–584, Theorem 1. <https://proceedings.mlr.press/v115/song20a.html>
