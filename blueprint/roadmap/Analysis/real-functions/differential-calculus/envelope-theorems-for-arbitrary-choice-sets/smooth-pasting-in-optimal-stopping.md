# Smooth pasting in optimal stopping

Let $(z(\tau))_{\tau \ge 0}$ be a continuous-time Markov process with state space $\Sigma$ and right-continuous paths, with flow payoff $\pi(z)$ in state $z$, termination payoff $\Omega(z)$ when the process is stopped in state $z$, and discount rate $r$. For a closed set $S \subseteq \Sigma$ let $T_S = \inf\{\tau : z(\tau) \in S\}$ be the first time the process enters $S$, and let

$$F(S, z_0) = \mathbb{E}\Big[\int_0^{T_S} e^{-r s}\,\pi(z(s))\,ds + e^{-r T_S}\,\Omega(z(T_S)) \,\Big|\, z(0) = z_0\Big]$$

be the expected payoff of the Markov policy that stops when the state lies in $S$. Let $V(z_0) = \sup_S F(S, z_0)$, and let $S^*$ be Markov optimal: $V(z_0) = F(S^*, z_0)$ for every $z_0$. If $\Omega$ and $V$ are differentiable, then for every $z_0 \in S^*$,

$$V(z_0) = \Omega(z_0) \qquad\text{and}\qquad \nabla V(z_0) = \nabla \Omega(z_0).$$

The page assumes that $\Sigma$ is an open subset of $\mathbb{R}^n$, so that differentiability of $\Omega$ and $V$ on $\Sigma$ is defined.

## Proof sketch

For $z_0 \in S^*$, $T_{S^*} = 0$, so $V(z_0) = F(S^*,z_0) = \Omega(z_0)$, while $T_\Sigma = 0$ gives $V(z) \ge F(\Sigma,z) = \Omega(z)$ for every $z$. So the differentiable function $V - \Omega \ge 0$ has a minimum at the interior point $z_0$, and its gradient vanishes there; this is the envelope inequality argument in each coordinate direction.

## Depends on

- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Paul Milgrom and Ilya Segal, "Envelope Theorems for Arbitrary Choice Sets", Econometrica 70(2) (2002), 583–601, doi:10.1111/1468-0262.00296 (author-hosted copy of the published article: https://web.stanford.edu/~isegal/envelope.pdf), Section 3.6, Corollary 6 with its proof (p. 599).
