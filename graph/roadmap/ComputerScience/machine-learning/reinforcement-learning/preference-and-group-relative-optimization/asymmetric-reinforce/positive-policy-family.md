# Positive differentiable family of policies

Let $Y$ be a response set and $d$ a natural
number. The family consists of an open set $U \subseteq \mathbb{R}^d$ and a finitely supported
probability distribution $\pi_\theta$ on $Y$ for every $\theta \in \mathbb{R}^d$. For every
$\theta \in U$ and $y \in Y$, $\pi_\theta(y) > 0$ and $\theta' \mapsto \log \pi_{\theta'}(y)$ is
differentiable at $\theta$.

## Sources

- C. Arnal et al., *Asymmetric REINFORCE*, NeurIPS 2025, Definition 4.1 (p. 4), which takes a trainable policy $\pi$ and the gradient $\nabla \log \pi(y)$. The open set of parameters in $\mathbb{R}^d$, the positivity of $\pi_\theta$ and the differentiability of $\theta \mapsto \log \pi_\theta(y)$ are added, so that the gradient is defined.
