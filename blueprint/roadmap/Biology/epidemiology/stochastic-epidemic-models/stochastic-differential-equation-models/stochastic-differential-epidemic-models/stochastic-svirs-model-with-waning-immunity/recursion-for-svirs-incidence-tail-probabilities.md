# Recursion for SVIRS incidence tail probabilities

This page concerns the number of new infections during an outbreak of a stochastic SVIRS epidemic chain with waning protection. It asks how to compute, one level of infectious count at a time and using the block structure of the chain's generator, the probabilities that this number reaches at least a given value.

**Model.** In a closed population of size $N$, the numbers of infectious $I(t)$, unprotected susceptible $S(t)$ and vaccinated $V(t)$ individuals (with $R = N - I - S - V$ temporarily immune) form a continuous-time Markov chain on $\mathcal{S} = \{(i,s,v) : i,s,v \ge 0,\ i + s + v \le N\}$ with transitions

| event | new state | rate |
|---|---|---|
| infection of a susceptible | $(i+1, s-1, v)$ | $\beta i s$ |
| infection of a vaccinated individual (vaccine failure) | $(i+1, s, v-1)$ | $h\beta i v$ |
| recovery | $(i-1, s, v)$ | $\gamma i$ |
| vaccination | $(i, s-1, v+1)$ | $\rho s$ |
| loss of vaccine protection | $(i, s+1, v-1)$ | $\theta v$ |
| loss of temporary immunity | $(i, s+1, v)$ | $\epsilon(N - i - s - v)$ |

with $\beta, \gamma, \epsilon, \rho, \theta > 0$ and vaccine failure factor $h \in [0,1]$.

**Levels and generator blocks.** Partition $\mathcal{S}$ into levels $\mathcal{S}(i) = \{(i,s,v) \in \mathcal{S}\}$, $0 \le i \le N$, of states with $i$ infectious individuals ($c_i = \binom{N-i+2}{2}$ states each). With states ordered by level, the generator of the chain is block tridiagonal with blocks $\mathbf A_{i,i'}$ ($|i - i'| \le 1$). Here $\mathbf A_{i,i'}$ is the $c_i \times c_{i'}$ matrix of transition rates from states in $\mathcal{S}(i)$ to states in $\mathcal{S}(i')$. So $\mathbf A_{j,j}$ holds the rates within level $j$, with diagonal entries $-q_{(j,s,v)}$, where $q_{(i,s,v)} = \beta i(s + hv) + \gamma i + \rho s + \theta v + \epsilon(N-i-s-v)$ is the total rate of leaving $(i,s,v)$, and $\mathbf A_{j,j}^{-1}$ is its inverse. The block $\mathbf A_{j+1,j}$ holds the recovery rates from level $j+1$ down to level $j$, and $\mathbf A_{m,m+1}$ holds the infection rates from level $m$ up to level $m+1$. $\mathbf 1$ and $\mathbf 0$ are the all-ones and all-zeros vectors of the dimension $c_i$ of the level concerned, and $\delta_{m,N}$ is Kronecker's delta (1 if $m = N$, 0 otherwise).

**Incidence and tail vectors.** Let $Z$ be the number of new infections occurring before the outbreak, started from one infectious individual, ends, that is, before the chain enters $\mathcal{S}(0)$. Given a start in a state $(i,s,v)$, $Z$ counts the new infections in the rest of the outbreak from that state. For each level $0 \le i \le N$ and each $k \ge 0$, the tail probability vector $\mathbf x_i^k$ is the $c_i$-dimensional vector $\big(\mathbb{P}(Z \ge k \mid \text{start in } (i,s,v))\big)_{(i,s,v) \in \mathcal{S}(i)}$. In particular, $\mathbf x_0^k$ is this vector for the level $\mathcal{S}(0)$, and $\mathbf x_{m+1}^{k-1}$ is the vector of level $m+1$ and order $k-1$. For $1 \le m \le N$ and $k \ge 1$, the vector $\mathbf d_m^k$ is defined by $\mathbf d_m^k = (1 - \delta_{m,N})\,\mathbf A_{m,m+1}\mathbf x_{m+1}^{k-1}$, the rates of an infection from level $m$ weighted by the tail probabilities of order $k-1$ one level up (zero for $m = N$).

**Theorem.** In the setting above, the tail probability vectors $\mathbf x_i^k = \big(\mathbb{P}(Z \ge k \mid \text{start in } (i,s,v))\big)_{(i,s,v) \in \mathcal{S}(i)}$ satisfy $\mathbf x_i^0 = \mathbf 1$, $\mathbf x_0^k = \mathbf 0$ for $k \ge 1$, and for $k \ge 1$ and $1 \le i \le N$

$$\mathbf x_i^k = -\mathbf A_{i,i}^{-1}\sum_{m=1}^{i}\Big[\prod_{j=i-1}^{m}\mathbf A_{j+1,j}\big(-\mathbf A_{j,j}^{-1}\big)\Big]\mathbf d_m^k, \qquad \mathbf d_m^k = (1 - \delta_{m,N})\,\mathbf A_{m,m+1}\mathbf x_{m+1}^{k-1},$$

where the product is taken with $j$ decreasing from $i-1$ on the left to $m$ on the right, and the empty product ($m = i$) is the identity.

## Proof sketch

Incidence counts infection transitions, which move the chain up one level. Conditioning on the first jump gives a linear system for the vectors $\mathbf x_i^k$ in terms of the vectors $\mathbf x_i^{k-1}$, since an upward jump uses up one infection. Level by level, this system reads $-\mathbf A_{i,i-1}\mathbf x_{i-1}^k - \mathbf A_{i,i}\mathbf x_i^k = \mathbf d_i^k$. The block-tridiagonal structure lets these equations be solved by forward elimination and back substitution, which avoids inverting the full generator of size $\binom{N+3}{3}$.

## Sources

- M. J. Lopez-Herrero and D. Taipe, "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", in *Lecture Notes in Computer Science*, Springer Nature Switzerland, 2025, 199–212, <https://doi.org/10.1007/978-3-031-83885-9_19>. Preprint version: arXiv:2410.14883 (2024), Theorem 1 in Section 3 (Incidence of the disease during an outbreak), <https://doi.org/10.48550/arXiv.2410.14883>.
