# Certain absorption of the SVIRS epidemic chain

This page concerns the long-run fate of a stochastic SVIRS epidemic chain in a closed population with waning vaccine protection and waning immunity. It asks which states the chain is eventually trapped in, and whether and how quickly the epidemic dies out.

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

**Proposition.** The states with neither infectious nor recovered individuals, $\mathcal{S}_A = \{(0, s, N-s) : 0 \le s \le N\}$, form a single closed communicating class; all other states are transient, so the epidemic dies out with probability one, in finite expected time.

## Depends on

- [Rate matrix](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Path of a continuous-time Markov chain](../../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Proof depends on

- Absorption of a finite-state continuous-time Markov chain into its closed class, certain and in finite expected time, which the source uses as a standard fact; no page on main.

## Sources

- M. J. Lopez-Herrero and D. Taipe, "Disease Incidence in a Stochastic SVIRS Model with Waning Immunity", in *Lecture Notes in Computer Science*, Springer Nature Switzerland, 2025, 199–212, <https://doi.org/10.1007/978-3-031-83885-9_19>. Preprint version: arXiv:2410.14883 (2024), model description (Section 2), Section 2.1 (Long term behavior), <https://doi.org/10.48550/arXiv.2410.14883>.
