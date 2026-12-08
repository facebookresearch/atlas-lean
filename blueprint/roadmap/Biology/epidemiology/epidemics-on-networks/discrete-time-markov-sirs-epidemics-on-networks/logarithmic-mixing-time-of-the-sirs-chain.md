# Logarithmic mixing time of the SIRS chain

This page concerns the exact discrete-time SIRS epidemic on a network, a Markov chain on $3^n$ configurations. It asks how fast the chain reaches its all-susceptible state when the infection probability is small compared with the recovery probability and the largest eigenvalue of the graph.

**Exact chain.** Let $G$ be a connected graph on $n$ nodes with adjacency matrix $A$, largest eigenvalue $\lambda_{\max}(A)$ and neighbourhoods $N_i$ (the set of neighbours of node $i$). Each node is in state $\xi_i(t) \in \{0, 1, 2\}$ (susceptible, infected, recovered). Fix probabilities $\beta \in [0,1]$, $\delta \in (0,1]$, $\gamma \in (0,1]$. Given the current configuration $X$, nodes update independently, and with $m_i = |\{j \in N_i : X_j = 1\}|$ the number of infected neighbours:

- a susceptible node becomes infected with probability $1 - (1-\beta)^{m_i}$ and otherwise stays susceptible;
- an infected node recovers with probability $\delta$ and otherwise stays infected;
- a recovered node returns to susceptible with probability $\gamma$ and otherwise stays recovered.

This defines a Markov chain on $\{0,1,2\}^n$ whose unique absorbing state (since $\delta, \gamma > 0$) is the all-susceptible configuration. Write $S$ for its transition matrix and $\pi$ for the point mass on the all-susceptible configuration. The mixing time is $t_{\mathrm{mix}}(\epsilon) = \min\{t : \sup_\mu \|\mu S^t - \pi\|_{TV} \le \epsilon\}$. Here $\mu$ ranges over initial distributions on $\{0,1,2\}^n$, and $\|\mu - \nu\|_{TV} = \frac12\sum_X|\mu_X - \nu_X|$ is the total-variation distance. A mixing time of order $O(\log n)$ means that, for each fixed $\epsilon \in (0,1)$, $t_{\mathrm{mix}}(\epsilon)$ is at most a constant multiple of $\log n$.

**Linear comparison.** Let $p_{R,i}(t)$ and $p_{I,i}(t)$ be the probabilities that node $i$ is recovered or infected at time $t$, and let $p(t)$ be the vector of these marginals. Let $I_n$ be the $n \times n$ identity matrix and

$$
\mathcal{M} = \begin{pmatrix}(1-\gamma)I_n & \delta I_n \\ 0 & (1-\delta)I_n + \beta A\end{pmatrix}.
$$

**Theorem.** If $\beta\lambda_{\max}(A)/\delta < 1$, the mixing time of the exact Markov chain is $O(\log n)$: the epidemic dies out quickly.

## Depends on

- [Spectral radius and die-out of SIS epidemics on graphs](../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Proof depends on

None.

## Expansion

The matrix $\mathcal{M}$ is block upper-triangular, so its spectral radius $\rho(\mathcal{M})$ is $\max\{1-\gamma, 1-\delta+\beta\lambda_{\max}(A)\}$, which is below $1$ exactly when $\beta\lambda_{\max}(A) < \delta$. For the exact chain, a linear-programming duality argument over all chain distributions with given marginals shows that the exact marginals obey the linear bound $p_{I,i}(t+1) \le (1-\delta)p_{I,i}(t) + \beta\sum_{j\in N_i}p_{I,j}(t)$, together with the exact recursion for $p_{R,i}$. So the vector of exact marginals is dominated componentwise by $\mathcal{M}^tp(0)$. The distance of the chain from the all-susceptible state is at most the expected number of non-susceptible nodes, $\sum_i(p_{R,i}(t) + p_{I,i}(t)) = O(n\,\rho(\mathcal{M})^t)$.

## Sources

- Navid Azizan Ruhi and Babak Hassibi, "SIRS Epidemics on Complex Networks: Concurrence of Exact Markov Chain and Approximated Models", arXiv:1503.07576 (2015), Section III, Theorem III.2, <https://doi.org/10.48550/arXiv.1503.07576>. Published version: 54th IEEE Conference on Decision and Control (CDC 2015), 2919–2926, <https://doi.org/10.1109/CDC.2015.7402660>; the locator above refers to the arXiv version.
