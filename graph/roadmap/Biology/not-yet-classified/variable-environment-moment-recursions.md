# Moment recursions in a variable environment

Let $S$ be a finite set of stages and $E$ a
finite set of environmental states. In environment $e$ an individual moves from stage $j$ to stage
$i$ with probability $P_e(i, j)$, where each matrix $P_e$ is column-stochastic (nonnegative entries,
each column summing to $1$), and collects a reward with law $q_e(i, j)$, a probability measure on
$\mathbb R$ under which every power $r^k$ of the reward is integrable; then the environment moves
from $e$ to $e'$ with probability $M(e', e)$, where $M$ is column-stochastic. Let $R_k[e]$ be the
matrix of $k$-th reward moments in environment $e$, $R_k[e](i, j) = \int r^k \, dq_e(i, j)(r)$. With
$E_{ie}$ the $S \times E$ matrix with a $1$ in entry $(i, e)$ and zeros elsewhere, $e_e$ the unit
vector of $e$ and $\mathbf 1$ the vector of ones, both indexed by $E$, $I_S$ the identity on the
stages and $\otimes$ the Kronecker product, let

$$K = \sum_{i \in S} \sum_{e \in E} E_{ie} \otimes E_{ie}^{\mathsf T}, \qquad
  \mathbb P = \sum_{e \in E} e_e e_e^{\mathsf T} \otimes P_e, \qquad
  \mathbb M = I_S \otimes M, \qquad
  \mathbb R_k = \sum_{e \in E} \mathbf 1 e_e^{\mathsf T} \otimes R_k[e]$$

be the vec-permutation matrix, the block-diagonal demographic matrix, the environmental matrix and
the reward-moment blocks, and let $\widetilde P = \mathbb M K \mathbb P K^{\mathsf T}$ and
$\widetilde R_k = K \mathbb R_k K^{\mathsf T}$, matrices indexed by the pairs (stage, environment).
Then the entry of $\widetilde P$ for the move from $(j, e)$ to $(i, e')$ is $M(e', e) P_e(i, j)$,
$\widetilde P$ is column-stochastic, and the entry of $\widetilde R_k$ for that move is
$R_k[e](i, j)$, the $k$-th moment of $q_e(i, j)$.

On the pairs, consider the chain with transition matrix $\widetilde P$ and reward law $q_e(i, j)$
on the move from $(j, e)$ to $(i, e')$. Its finite-horizon law from a pair is the probability
measure on the pairs $x_0, \dots, x_t$ and the rewards $r_0, \dots, r_{t-1}$ of its first $t$ moves:
the point mass at the path that consists of the pair alone for $t = 0$, and for $t + 1$ the sum
over the next pair $y$ of the probability of moving to $y$ times the image of the product of the
reward law of that move and the law of horizon $t$ from $y$ under putting the pair and the first
reward in front. Let $\widetilde\rho_k(t)$ be the vector, by starting pair, of the $k$-th moments of
the total reward $r_0 + \dots + r_{t-1}$ under these laws. Then for all $k$ and $t$

$$\widetilde\rho_k(t + 1) = \sum_{j=0}^{k} \binom{k}{j}
  (\widetilde P \circ \widetilde R_{k-j})^{\mathsf T} \widetilde\rho_j(t),$$

where $\circ$ is the entrywise product. For nonnegative weights $\pi_e$ on the environments, every
$k$, $t$ and stage $i$, the entry at $i$ of $(I_S \otimes \pi^{\mathsf T}) \widetilde\rho_k(t)$
is the integral of $(r_0 + \dots + r_{t-1})^k$ against the sum over $e$ of $\pi_e$ times the
finite-horizon law from $(i, e)$; for a probability vector $\pi$, such as a stationary
distribution of $M$, that sum is the law of the first $t$ moves from stage $i$ when the initial
environment is drawn from $\pi$.

## Sources

- H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive output", PLoS ONE 6(6) (2011), e20809, section "Lifetime reproduction in variable environments", Eqs. (37)–(53), which are stated there for life-cycle matrices with an absorbing death state and reward moments of orders $1$, $2$ and $3$, with the moments of lifetime reward averaged over the stationary distribution of the environment; Eq. (50) writes the reward-moment matrices as $\mathbb R_j K^{\mathsf T}$. The matrices $\widetilde R_k = K \mathbb R_k K^{\mathsf T}$, the entries of $\widetilde P$ and $\widetilde R_k$, the column sums of $\widetilde P$, and the averages of the finite-horizon moments over nonnegative weights are derived here.
