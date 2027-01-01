# Gradient of the average cost of a finite Markov decision problem

Let $\mathcal X$ and $\mathcal U$ be finite sets of states and actions, $p(y\mid x,u)$ transition probabilities and $c(x,u)$ real one-stage costs. Let $\Theta\subseteq\mathbb R^n$ be open, and for $\theta\in\Theta$ let $\mu_\theta(u\mid x)>0$ be a randomized policy that is differentiable in $\theta$. Suppose that the transition matrix $P_\theta(x,y)=\sum_u\mu_\theta(u\mid x)p(y\mid x,u)$ is irreducible for every $\theta$. Write $\pi_\theta$ for its stationary distribution, $\eta_\theta(x,u)=\pi_\theta(x)\mu_\theta(u\mid x)$, and

$$
\bar\alpha(\theta)=\sum_{x,u}\eta_\theta(x,u)c(x,u),\qquad \psi_\theta(x,u)=\nabla_\theta\ln\mu_\theta(u\mid x).
$$

Let $V_\theta$ be a solution of the Poisson equation $V_\theta(x)=\sum_u\mu_\theta(u\mid x)\bigl(c(x,u)-\bar\alpha(\theta)+\sum_yp(y\mid x,u)V_\theta(y)\bigr)$, which exists and is unique up to an additive constant, and

$$
Q_\theta(x,u)=c(x,u)-\bar\alpha(\theta)+\sum_yp(y\mid x,u)V_\theta(y).
$$

1. The average cost $\bar\alpha$ is differentiable in $\Theta$, and $\nabla\bar\alpha(\theta)=\sum_{x,u}\eta_\theta(x,u)Q_\theta(x,u)\psi_\theta(x,u)$.
2. **Compatible approximation.** Let $q$ be a function on $\mathcal X\times\mathcal U$ and $k$ a real number such that $\sum_{x,u}\eta_\theta(Q_\theta-q-k)\,\psi^i_\theta=0$ for each component $\psi^i_\theta$ of $\psi_\theta$. Then $\nabla\bar\alpha(\theta)=\sum_{x,u}\eta_\theta(x,u)q(x,u)\psi_\theta(x,u)$.

In particular assertion 2 holds for the orthogonal projection $q$ of $Q_\theta$ in $L^2(\eta_\theta)$ onto any space of functions that contains the components of $\psi_\theta$.

## Depends on

- [Markov decision process](../../../../../heuristic-search-and-planning/value-iteration/mdp.md)
- [Unique stationary distribution of a stochastic matrix with a state reachable from all](../../../../../../Probability/markov-chains/mixing-times-and-card-shuffling/convergence-theorem-for-finite-markov-chains/exists-unique-stationary-of-reachable.md)

## Proof depends on

- [Poisson equation for a stochastic matrix with a unique stationary distribution](../../../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/exists-sub-mul-vec-eq.md)

## Expansion

First find the places of the average-cost case and of the compatible approximation in the two cited articles. A good expansion then proves an exact formula for the difference of the average costs of two policies, from which the derivative follows by continuity of the stationary distribution.

## Related topics

- [Policy gradient theorem](../../../policy-gradient-theorem.md), for discounted problems

## Sources

- R. S. Sutton, D. McAllester, S. Singh and Y. Mansour, *Policy gradient methods for reinforcement learning with function approximation*, NIPS 1999, Theorem 1 (not read; unverified), for the gradient formula.
- V. R. Konda and J. N. Tsitsiklis, *On actor-critic algorithms*, SIAM Journal on Control and Optimization 42(4), 1143–1166, 2003, Assumption 2.1 (not read; unverified), for the setting.
- The form given here and its proof are derived here.
