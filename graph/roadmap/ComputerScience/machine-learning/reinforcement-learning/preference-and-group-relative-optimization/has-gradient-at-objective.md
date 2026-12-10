# The expected AsymRE direction is the gradient of the expected objective

Let `Y` be a finite
set, let $r : Y \to \mathbb{R}$ be a reward, let the behavior policy `μ` be a probability
distribution on `Y`, let $V \in \mathbb{R}$ be a baseline, and let $\pi_\theta$ be a family of
policies with parameters `θ` in an open subset of $\mathbb{R}^d$, with $\pi_\theta(y) > 0$ and
$\theta \mapsto \log \pi_\theta(y)$ differentiable for every $y \in Y$. At every parameter `θ`, the
expected AsymRE direction $\sum_{y \in Y} \mu(y) (r(y) - V) \nabla_\theta \log \pi_\theta(y)$ is the
gradient at `θ` of $\theta' \mapsto \sum_{y \in Y} \mu(y) \log \pi_{\theta'}(y) (r(y) - V)$.

The family is a `PositivePolicyFamily Y d`, and `objective_policy` identifies the sum with
`objective` on the open set.

## Sources

- C. Arnal et al., *Asymmetric REINFORCE*, NeurIPS 2025, Definition 4.1 (p. 4): "This corresponds to a stochastic gradient ascent on the expected objective".
