# Expected objective of asymmetric REINFORCE

Let $Y$ be a finite set, let
$r : Y \to \mathbb{R}$ be a reward, let the behavior policy $\mu$ be a probability distribution on
$Y$ and let $V \in \mathbb{R}$ be a baseline. For a policy $\pi$ with $\pi(y) > 0$ for every
$y \in Y$, the expected objective of asymmetric REINFORCE is
$J(\pi) = \mathbb{E}_{y \sim \mu}[\log \pi(y) (r(y) - V)]$.

The expectation is the finite sum $\sum_{y} \mu(y) (\log \pi(y) (r(y) - V))$. A policy positive on
$Y$ is an element of the subtype `{π : StdSimplex ℝ Y // ∀ y, 0 < π.weights y}`, where the logarithm
is defined. The source's Definition 4.1 takes no finite set; its tabular analysis (Theorem 4.2)
takes a finite set $Y$.

## Sources

- C. Arnal, G. Narozniak, V. Cabannes, Y. Tang, J. Kempe and R. Munos, *Asymmetric REINFORCE for off-Policy Reinforcement Learning: Balancing positive and negative rewards*, NeurIPS 2025, Definition 4.1, equation (1) (p. 4).
