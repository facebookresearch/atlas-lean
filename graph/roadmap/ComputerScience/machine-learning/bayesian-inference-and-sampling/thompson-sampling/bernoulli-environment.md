# Bernoulli bandit

For a parameter vector $q \in \mathbb{R}^k$, the stochastic bandit in
which arm $i$ pays the real reward $1$ with probability $\bar q_i$ and $0$ with probability
$1 - \bar q_i$, where $\bar q_i$ is $q_i$ clipped to $[0, 1]$.

## Sources

- S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*, J. ACM 64(5), 2017, DOI 10.1145/3088510; corrected author copy http://www.columbia.edu/~sa3305/papers/j3-corrected.pdf, §1.2 (p. A:4) (the Bernoulli bandit, with rewards $0$ or $1$ and probability $\mu_i$ of reward $1$ on arm $i$); the source does not clip parameters outside $[0, 1]$.
