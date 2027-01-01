# Binomial stationary law of the SVIRS chain

This page concerns a stochastic SVIRS epidemic chain in a closed population once the infection has disappeared and nobody is temporarily immune. It asks how, in the long run, the population is distributed between susceptible and vaccinated individuals.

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

**Notation.** $\mathcal{S}_A = \{(0, s, N-s) : 0 \le s \le N\}$ is the set of states with neither infectious nor recovered individuals. On $\mathcal{S}_A$, a birth of the susceptible count $s$ is the end of vaccine protection of a vaccinated individual, at rate $\theta(N-s)$, and a death is the vaccination of a susceptible individual, at rate $\rho s$. For $0 \le s \le N$, $p_s$ denotes the stationary probability of the state $(0, s, N-s)$, with $s$ susceptible and $N-s$ vaccinated individuals, and $\binom{N}{s}$ is the binomial coefficient.

**Proposition.** On $\mathcal{S}_A$ the chain is a finite birth–death process of the susceptible count driven by vaccination and waning protection, and its stationary law is binomial:

$$p_s = \binom{N}{s}\Big(\frac{1}{1 + \rho/\theta}\Big)^{s}\Big(\frac{\rho/\theta}{1 + \rho/\theta}\Big)^{N-s}, \qquad 0 \le s \le N,$$

so each individual is independently susceptible with probability $\theta/(\theta + \rho)$ in the long run.

## Depends on

- [Rate matrix](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Binomial law as a probability measure](../../../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)

## Proof depends on

- [Stationary law of a finite birth–death chain](../../../../../../Probability/markov-chains/birth-death-processes/stationary-law-of-a-finite-birth-death-chain.md)
- [Certain absorption of the SVIRS epidemic chain](certain-absorption-of-the-svirs-epidemic-chain.md)

## Sources

- M. J. Lopez-Herrero and D. Taipe, "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", in *Lecture Notes in Computer Science*, Springer Nature Switzerland, 2025, 199–212, <https://doi.org/10.1007/978-3-031-83885-9_19>. Preprint version: arXiv:2410.14883 (2024), model description (Section 2), Section 2.1 (Long term behavior), <https://doi.org/10.48550/arXiv.2410.14883>.
