# Existence of optimal martingale transport plans

Let $\mu, \nu$ be probability measures on $\mathbb R$ with finite first moment and $\Pi_M(\mu, \nu) \ne \emptyset$, and let $c : \mathbb R^2 \to\, ]-\infty, \infty]$ be lower semicontinuous with $c(x, y) \ge -K(1 + |x| + |y|)$ for a constant $K$. Then some martingale transport plan $\pi$ from $\mu$ to $\nu$ satisfies $\int c\,d\pi = \inf_{\pi' \in \Pi_M(\mu, \nu)} \int c\,d\pi'$.

## Depends on

- [The martingale optimal transport problem and competitors](martingale-optimal-transport-problem-and-competitors.md)

## Proof depends on

- [Weak limits of martingale transport plans](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/weak-limits-of-martingale-transport-plans.md)
- [Lower semicontinuity of the total cost](../../monge-kantorovich-existence-theorem/lower-semicontinuous-lintegral.md)

## Proof

Let $\tilde c(x, y) = c(x, y) + K(1 + |x| + |y|) \ge 0$, which is lower semicontinuous. For every coupling $\pi$ of $\mu$ and $\nu$,

$$\int c\,d\pi = \int \tilde c\,d\pi - K(1 + \int |x|\,d\mu + \int |y|\,d\nu),$$

so the two functionals differ by a constant on $\Pi_M(\mu, \nu)$. The functional $\pi \mapsto \int \tilde c\,d\pi$ is lower semicontinuous for weak convergence: $\tilde c$ is the increasing limit of the bounded continuous functions $\tilde c_n(z) = \min(n, \inf_w (\tilde c(w) + n |z - w|))$, so $\int \tilde c\,d\pi = \sup_n \int \tilde c_n\,d\pi$ by monotone convergence, a supremum of continuous functionals. On the nonempty set $\Pi_M(\mu, \nu)$, which is weakly compact, a lower semicontinuous functional with values in $]-\infty, \infty]$ attains its infimum.

## Sources

- M. Beiglböck, P. Henry-Labordère and F. Penkner, "Model-independent bounds for option prices: a mass transport approach", *Finance and Stochastics* 17(3):477–501, 2013, <https://doi.org/10.1007/s00780-013-0205-8>, read from the copy that the first author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file BHLP_05_21.pdf): Corollary 1.1 (the supremum is attained) and the end of the proof of Theorem 1, where attainment follows from the compactness of the martingale transport plans and lower semicontinuity of the cost functional.
