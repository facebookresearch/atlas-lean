# Unique endemic state of the SIRS mean-field map

This page concerns the mean-field approximation of the discrete-time SIRS epidemic on a network. It asks which fixed points other than the origin the map has when the infection probability is large compared with the recovery probability and the largest eigenvalue of the graph.

**Setting.** Let $G$ be a connected graph on $n$ nodes with adjacency matrix $A$, largest eigenvalue $\lambda_{\max}(A)$ and neighbourhoods $N_i$ (the set of neighbours of node $i$). Fix probabilities $\beta \in [0,1]$, $\delta \in (0,1]$, $\gamma \in (0,1]$. Here $\beta$ is the infection probability on each link, $\delta$ is the recovery probability and $\gamma$ is the probability that a recovered node returns to susceptible. The numbers $P_{R,i}(t)$ and $P_{I,i}(t)$ approximate the probabilities that node $i$ is recovered or infected at time $t$, with $P_{R,i}, P_{I,i} \ge 0$ and $P_{R,i} + P_{I,i} \le 1$.

**Nonlinear map.** The mean-field map on $(P_{R,i}, P_{I,i})_{i=1}^n$ is

$$
P_{R,i}(t+1) = (1-\gamma)P_{R,i}(t) + \delta P_{I,i}(t), \qquad P_{I,i}(t+1) = (1-\delta)P_{I,i}(t) + \Big(1 - \prod_{j\in N_i}(1 - \beta P_{I,j}(t))\Big)(1 - P_{R,i}(t) - P_{I,i}(t)).
$$

The origin is a fixed point of this map. A nontrivial fixed point is a fixed point other than the origin.

**Theorem.** If $\beta\lambda_{\max}(A)/\delta > 1$, the nonlinear map has a unique nontrivial fixed point (the endemic state).

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof is a monotonicity argument for the fixed-point equations reduced to the infected coordinates.

## Sources

- Navid Azizan Ruhi and Babak Hassibi, "SIRS Epidemics on Complex Networks: Concurrence of Exact Markov Chain and Approximated Models", arXiv:1503.07576 (2015), Section IV, Theorem IV.1, <https://doi.org/10.48550/arXiv.1503.07576>. Published version: 54th IEEE Conference on Decision and Control (CDC 2015), 2919–2926, <https://doi.org/10.1109/CDC.2015.7402660>; the locator above refers to the arXiv version.
