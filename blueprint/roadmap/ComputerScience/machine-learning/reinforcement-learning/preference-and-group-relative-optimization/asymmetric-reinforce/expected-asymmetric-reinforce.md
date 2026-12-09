# Expected asymmetric REINFORCE

Let $Y$ be a finite set, let $r : Y \to \mathbb{R}$ be a reward, let the behavior policy $\mu$ be a probability distribution on $Y$ and let $V \in \mathbb{R}$ be a baseline. The expected reward of a policy $\pi$, a probability distribution on $Y$, is $V^\pi = \mathbb{E}_{y \sim \pi}[r(y)]$. For a policy $\pi_\theta$ with parameters $\theta$ in an open subset of $\mathbb{R}^d$, with $\pi_\theta(y) > 0$ and $\theta \mapsto \log \pi_\theta(y)$ differentiable for every $y \in Y$, the expected asymmetric REINFORCE (expected AsymRE) is a gradient ascent in the direction

$$\mathbb{E}_{y \sim \mu}\bigl[\nabla_\theta \log \pi_\theta(y) \, (r(y) - V)\bigr] = \sum_{y \in Y} \mu(y) \, (r(y) - V) \, \nabla_\theta \log \pi_\theta(y),$$

and its expected objective, for a policy $\pi$ with $\pi(y) > 0$ for every $y \in Y$, is

$$J(\pi) = \mathbb{E}_{y \sim \mu}\bigl[\log \pi(y) \, (r(y) - V)\bigr].$$

## Remarks

*The source.* Arnal and coauthors write: "In reinforcement learning (RL), the task is to maximize the expected reward $V^\pi \overset{\mathrm{def}}{=} \mathbb{E}_{y \sim \pi}[r(y)]$ (2) of a trainable current policy $\pi$ given some reward function $r$." (Section 3, p. 3), and: "Definition 4.1 (Expected AsymRE and AsymRE). Given a behavior policy $\mu$ and a baseline $V \in \mathbb{R}$, the expected Asymmetric REINFORCE is a gradient ascent in the direction $\mathbb{E}_{y \sim \mu}[\nabla \log \pi(y)\,(r(y) - V)]$, The Asymmetric REINFORCE is its stochastic counterpart using samples drawn from $\mu$. This corresponds to a stochastic gradient ascent on the expected objective: $J(\pi) = \mathbb{E}_{y \sim \mu}[\log \pi(y)\,(r(y) - V)]$. (1) Note that it does not coincide with the expected reward of $\pi$, which is our true objective." (Section 4, p. 4). The statement takes a finite set $Y$, as in their tabular analysis, and a policy positive on $Y$, where the logarithm is defined.

## Depends on

- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/real-logarithm/log.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

None.

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe, R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, Advances in Neural Information Processing Systems 38 (NeurIPS 2025), main track; the page numbers are those of the proceedings version. Also arXiv:2506.20520v2, where Definition 4.1 is on p. 4, Theorem 4.2 on pp. 4–5, the operator and Theorem 4.3 on p. 5, and the proof of Theorem 4.3 in Appendix A.2, pp. 18–20.
