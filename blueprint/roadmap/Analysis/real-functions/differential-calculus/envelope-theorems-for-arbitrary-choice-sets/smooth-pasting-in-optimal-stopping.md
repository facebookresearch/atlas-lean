# Smooth pasting in optimal stopping

Let the state space $\Sigma$ be an open subset of $\mathbb{R}^n$ and let $\mathcal{S}$ be a family of closed stopping sets $S \subseteq \Sigma$ with values $F(S, z_0) \in \mathbb{R}$ for each initial state $z_0 \in \Sigma$, where $\Sigma \in \mathcal{S}$, and let $\Omega : \Sigma \to \mathbb{R}$ be the termination payoff. Suppose that $F(\Sigma, z_0) = \Omega(z_0)$ for every $z_0$ (stopping at once), and that $F(S, z_0) = \Omega(z_0)$ whenever $z_0 \in S$ (a policy stops at once when it starts in its stopping set). Let $V(z_0) = \sup_{S \in \mathcal{S}} F(S, z_0)$, and let $S^* \in \mathcal{S}$ be optimal: $F(S^*, z_0) = V(z_0)$ for every $z_0$. If $\Omega$ and $V$ are differentiable, then for every $z_0 \in S^*$,

$$V(z_0) = \Omega(z_0) \qquad\text{and}\qquad \nabla V(z_0) = \nabla \Omega(z_0).$$

In the source's model, $F(S,z_0)$ is the expected discounted payoff of stopping a right-continuous Markov process at its first entry time $T_S$ into $S$, with flow payoff before stopping and payoff $\Omega$ at stopping; both properties hold because $T_S = 0$ when the process starts in $S$.

## Proof sketch

For $z_0 \in S^*$, $V(z_0) = F(S^*,z_0) = \Omega(z_0)$, while $V(z) \ge F(\Sigma,z) = \Omega(z)$ for every $z$. So the differentiable function $V - \Omega \ge 0$ has a minimum at the interior point $z_0$, and its gradient vanishes there; this is the envelope inequality argument in each coordinate direction.

## Depends on

- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.6, Corollary 6 with its proof (p. 599).
