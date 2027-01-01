# Recursion for SVIRS incidence factorial moments

This page concerns the number of new infections during an outbreak of a stochastic SVIRS epidemic chain with waning protection. It asks how to compute the factorial moments of this number, which give its mean and variance, one level of infectious count at a time, using the block structure of the chain's generator.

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

**Levels and generator blocks.** Partition $\mathcal{S}$ into levels $\mathcal{S}(i) = \{(i,s,v) \in \mathcal{S}\}$, $0 \le i \le N$, of states with $i$ infectious individuals ($c_i = \binom{N-i+2}{2}$ states each). With states ordered by level, the generator of the chain is block tridiagonal with blocks $\mathbf A_{i,i'}$ ($|i - i'| \le 1$). Here $\mathbf A_{i,i'}$ is the $c_i \times c_{i'}$ matrix of transition rates from states in $\mathcal{S}(i)$ to states in $\mathcal{S}(i')$. So $\mathbf A_{i,i}$ holds the rates within level $i$, with diagonal entries $-q_{(i,s,v)}$, where $q_{(i,s,v)} = \beta i(s + hv) + \gamma i + \rho s + \theta v + \epsilon(N-i-s-v)$ is the total rate of leaving $(i,s,v)$. The block $\mathbf A_{i,i-1}$ holds the recovery rates from level $i$ down to level $i-1$, and $\mathbf A_{i,i+1}$ holds the infection rates from level $i$ up to level $i+1$. $\mathbf 1$ and $\mathbf 0$ are the all-ones and all-zeros vectors of the dimension $c_i$ of the level concerned, and $\delta_{i,N}$ is Kronecker's delta (1 if $i = N$, 0 otherwise).

**Incidence and moment vectors.** Let $Z$ be the number of new infections occurring before the outbreak, started from one infectious individual, ends, that is, before the chain enters $\mathcal{S}(0)$. Given a start in a state $(i,s,v)$, $Z$ counts the new infections in the rest of the outbreak from that state. For each level $0 \le i \le N$ and each $k \ge 0$, $\mathbf m_i^k$ is the $c_i$-dimensional vector of factorial moments of order $k$ of $Z$ given a start in each state $(i,s,v) \in \mathcal{S}(i)$. Its entries are $\mathbb{E}\big[Z(Z-1)\cdots(Z-k+1) \mid \text{start in } (i,s,v)\big]$ for $k \ge 1$ and, for $k = 0$, the total mass $\sum_{j \ge 0}\mathbb{P}(Z = j \mid \text{start in } (i,s,v))$.

**Auxiliary matrices and vectors.** For $k \ge 1$ and $1 \le i \le N$, let $\mathbf D_i^k = (1 - \delta_{i,N})\,k\,\mathbf A_{i,i+1}\mathbf m_{i+1}^{k-1}$. The $c_i \times c_i$ matrices $\mathbf B_{i,i}$, $1 \le i \le N$, are defined recursively by $\mathbf B_{1,1} = \mathbf A_{1,1}$ and $\mathbf B_{i,i} = \mathbf A_{i,i} - \mathbf A_{i,i-1}\mathbf B_{i-1,i-1}^{-1}\mathbf A_{i-1,i}$ for $2 \le i \le N$. Here $\mathbf B_{i-1,i-1}^{-1}$ is the inverse of the matrix of the previous level, and $\mathbf B_{N,N}$ is the matrix of the last level. The $c_i$-dimensional vectors $\mathbf C_i^k$, $1 \le i \le N$, are defined recursively by $\mathbf C_1^k = \mathbf D_1^k$ and $\mathbf C_i^k = \mathbf D_i^k - \mathbf A_{i,i-1}\mathbf B_{i-1,i-1}^{-1}\mathbf C_{i-1}^k$ for $2 \le i \le N$. $\mathbf C_N^k$ is the vector of the last level.

**Theorem.** In the setting above, the factorial moments $\mathbf m_i^k$ of $Z$ satisfy $\mathbf m_i^0 = \mathbf 1$, $\mathbf m_0^k = \mathbf 0$ for $k \ge 1$, and, for $k \ge 1$, $\mathbf m_N^k = -\mathbf B_{N,N}^{-1}\mathbf C_N^k$ and $\mathbf m_i^k = -\mathbf B_{i,i}^{-1}(\mathbf A_{i,i+1}\mathbf m_{i+1}^k + \mathbf C_i^k)$ for $1 \le i \le N-1$, with $\mathbf B_{i,i}$, $\mathbf C_i^k$ and $\mathbf D_i^k$ as defined above.

## Depends on

- [Rate matrix](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Expected value of a random variable](../../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above.

- The recursions are stable schemes for the mass distribution and the moments of the incidence (Section 5).
- In the source's numerical results, the expected incidence decreases as the initial proportion of vaccinated individuals relative to susceptible ones increases (Section 4).

## Sources

- M. J. Lopez-Herrero and D. Taipe, "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", in *Lecture Notes in Computer Science*, Springer Nature Switzerland, 2025, 199–212, <https://doi.org/10.1007/978-3-031-83885-9_19>. Preprint version: arXiv:2410.14883 (2024), model description (Section 2), Theorem 2 in Section 3 (Incidence of the disease during an outbreak), <https://doi.org/10.48550/arXiv.2410.14883>.
