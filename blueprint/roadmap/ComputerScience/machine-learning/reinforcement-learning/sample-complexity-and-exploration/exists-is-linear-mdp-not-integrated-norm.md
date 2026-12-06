# The integrated normalization does not follow from the bound on the total masses

There are
an episodic Markov decision process with two states, one action and one stage, and a feature map
$\phi$ into $\mathbb{R}^2$ with values in the probability simplex, such that the process is a
linear MDP with feature map $\phi$ and no pair of signed measures $\mu = (\mu^{(1)}, \mu^{(2)})$
that represents its transitions, $\mathbb{P}(B \mid x, a) = \sum_i \phi(x, a)_i \, \mu^{(i)}(B)$
for all $(x, a)$ and every measurable $B$, satisfies the integrated normalization. In particular
the signed measures of the linear MDP, whose vector of total masses has norm at most
$\sqrt 2 = \sqrt d$, do not satisfy it.

Proof idea: the transitions keep the state, the rewards are $0$, and the features of the states
$0$ and $1$ are $(3/5, 2/5)$ and $(2/5, 3/5)$, in the probability simplex. The signed measures
$\mu^{(1)} = 3 \delta_0 - 2 \delta_1$ and $\mu^{(2)} = 3 \delta_1 - 2 \delta_0$ represent the
transitions, with total masses $(1, 1)$. The features span $\mathbb{R}^2$, so every pair that
represents the transitions gives the state $0$ the masses $3$ and $-2$, and the indicator of
$\{0\}$ has integrals of norm $\sqrt{13} > \sqrt 2$.

## Sources

- A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and Representation Learning of Low Rank MDPs*, arXiv:2006.10814v2, Definition 1 (the integrated normalization), and C. Jin, Z. Yang, Z. Wang and M. I. Jordan, *Provably Efficient Reinforcement Learning with Linear Function Approximation*, arXiv:1907.05388v2, Assumption A (the linear MDP and its normalization); neither source states this result.
