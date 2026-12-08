# Global stability of the SIRS mean-field origin

This page concerns two approximations of the discrete-time SIRS epidemic on a network: the mean-field map and its linearisation at the origin. It asks when the origin, where every node is susceptible, attracts every trajectory of both maps.

**Setting.** Let $G$ be a connected graph on $n$ nodes with adjacency matrix $A$, largest eigenvalue $\lambda_{\max}(A)$ and neighbourhoods $N_i$ (the set of neighbours of node $i$). Fix probabilities $\beta \in [0,1]$, $\delta \in (0,1]$, $\gamma \in (0,1]$. Here $\beta$ is the infection probability on each link, $\delta$ is the recovery probability and $\gamma$ is the probability that a recovered node returns to susceptible. The numbers $P_{R,i}(t)$ and $P_{I,i}(t)$ approximate the probabilities that node $i$ is recovered or infected at time $t$, with $P_{R,i}, P_{I,i} \ge 0$ and $P_{R,i} + P_{I,i} \le 1$.

**Approximations.** The mean-field map on $(P_{R,i}, P_{I,i})_{i=1}^n$ is

$$
P_{R,i}(t+1) = (1-\gamma)P_{R,i}(t) + \delta P_{I,i}(t), \qquad P_{I,i}(t+1) = (1-\delta)P_{I,i}(t) + \Big(1 - \prod_{j\in N_i}(1 - \beta P_{I,j}(t))\Big)(1 - P_{R,i}(t) - P_{I,i}(t)),
$$

and its linearisation at the origin is $(\tilde P_R, \tilde P_I)(t+1) = \mathcal{M}(\tilde P_R, \tilde P_I)(t)$. Here $\tilde P_R = (\tilde P_{R,i})_{i=1}^n$, $\tilde P_I = (\tilde P_{I,i})_{i=1}^n$, $I_n$ is the $n \times n$ identity matrix and

$$
\mathcal{M} = \begin{pmatrix}(1-\gamma)I_n & \delta I_n \\ 0 & (1-\delta)I_n + \beta A\end{pmatrix}.
$$

A fixed point of a map is globally stable if every trajectory of the map converges to it.

**Proposition.** If $\beta\lambda_{\max}(A)/\delta < 1$, the origin is a globally stable fixed point of both the linear and the nonlinear map.

## Depends on

None.

## Proof depends on

None.

## Expansion

The matrix $\mathcal{M}$ is block upper-triangular, so its spectral radius is $\max\{1-\gamma, 1-\delta+\beta\lambda_{\max}(A)\}$, which is below $1$ exactly when $\beta\lambda_{\max}(A) < \delta$. Using $1 - \prod_j(1-\beta P_{I,j}) \le \beta\sum_jP_{I,j}$, the infected coordinates of the nonlinear map are dominated componentwise by those of the linear map.

## Sources

- Navid Azizan Ruhi and Babak Hassibi, "SIRS Epidemics on Complex Networks: Concurrence of Exact Markov Chain and Approximated Models", arXiv:1503.07576 (2015), Section III, Proposition III.1, <https://doi.org/10.48550/arXiv.1503.07576>. Published version: 54th IEEE Conference on Decision and Control (CDC 2015), 2919–2926, <https://doi.org/10.1109/CDC.2015.7402660>; the locator above refers to the arXiv version.
