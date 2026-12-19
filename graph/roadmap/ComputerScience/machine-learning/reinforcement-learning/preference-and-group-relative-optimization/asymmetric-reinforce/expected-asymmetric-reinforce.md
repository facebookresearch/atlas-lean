# Expected asymmetric REINFORCE

Let $Y$ be a finite set, let $r : Y \to \mathbb{R}$ be a
reward, let the behavior policy $\mu$ be a probability distribution on $Y$ and let $V \in \mathbb{R}$
be a baseline. For a policy $\pi_\theta$ with parameters $\theta$ in an open subset of $\mathbb{R}^d$,
with $\pi_\theta(y) > 0$ and $\theta \mapsto \log \pi_\theta(y)$ differentiable for every $y \in Y$,
the expected asymmetric REINFORCE direction at $\theta$ is
$\mathbb{E}_{y \sim \mu}[\nabla_\theta \log \pi_\theta(y) (r(y) - V)]
= \sum_{y \in Y} \mu(y) (r(y) - V) \nabla_\theta \log \pi_\theta(y)$.

## Remarks

The source's claims beyond the statement above. In their Definition 4.1 (Section 4, p. 4), Arnal and coauthors call Asymmetric REINFORCE the stochastic version of the expected method, built from samples of $\mu$, and they stress that the expected objective differs from the expected reward of $\pi$, the quantity they actually want to maximize. The expected objective $J(\pi) = \mathbb{E}_{y \sim \mu}[\log \pi(y)\,(r(y) - V)]$ is the page [Expected objective of asymmetric REINFORCE](objective.md), and that the direction is its gradient is the page [The expected AsymRE direction is the gradient of the expected objective](../has-gradient-at-objective.md).

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
