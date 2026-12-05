# Ergodic recurrent class and stationary distribution of Ericson–Pakes industry dynamics

In an Ericson–Pakes MPE on a finite industry state space, a stationary industry distribution always exists; when some fixed industry state $\bar{s} \in \mathcal{S}$ is reachable from every state under the equilibrium transition matrix, there is a unique irreducible recurrent class and unique ergodic stationary distribution.

Let $(\bar{V}^*, x^*, p^{\mathrm{stay}*}, p^{\mathrm{ent}*})$ be a [Markov perfect equilibrium](markov-perfect-equilibrium-of-dynamic-oligopoly.md) of an [Ericson–Pakes dynamic industry game](ericson-pakes-dynamic-industry-game.md) on the finite industry state space $\mathcal{S}$, inducing the stationary transition matrix $Q^*(s, s') = \mathbb{P}(s_{t+1} = s' \mid s_t = s)$ on $\mathcal{S}$.

**Theorem (Ericson–Pakes 1995, Section III, Theorem 2).**

1. **Existence of a stationary distribution:** Because $\mathcal{S}$ is finite and nonempty, the Markov chain $\{s_t\}_{t=0}^{\infty}$ with transition matrix $Q^*$ admits at least one stationary distribution $\mu^* \in \Delta(\mathcal{S})$ satisfying $\mu^* Q^* = \mu^*$, supported on the union of closed communicating recurrent classes of $Q^*$.
2. **Unique ergodic recurrent class:** If in addition there exists a fixed state $\bar{s} \in \mathcal{S}$ reachable in finitely many steps with positive probability from every state $s \in \mathcal{S}$ under $Q^*$ (such as the state with all active firms at the lowest quality level in Ericson–Pakes Appendix Lemmas 6–8), then $Q^*$ possesses a unique closed irreducible recurrent class $\mathcal{R} \subseteq \mathcal{S}$ entered almost surely in finite time from every initial state, a unique stationary distribution $\mu^*$ supported on $\mathcal{R}$, and time averages of any observable industry statistic $h(s_t)$ converge almost surely to $\sum_{s \in \mathcal{S}} \mu^*(s) h(s)$.

**Proof sketch.** Part 1 follows from existence of a stationary distribution for any finite-state Markov chain. Under reachability of $\bar{s}$ from every $s \in \mathcal{S}$, every closed communicating class must contain $\bar{s}$, forcing a unique closed irreducible recurrent class $\mathcal{R} \subseteq \mathcal{S}$; because $\mathcal{S}$ is finite, the chain enters $\mathcal{R}$ almost surely in finite time from any initial state, and the occupation strong law for finite irreducible Markov chains restricted to $\mathcal{R}$ yields almost-sure convergence of time averages to $\mu^*$.

## Depends on

- [Ericson–Pakes dynamic oligopoly industry game](ericson-pakes-dynamic-industry-game.md)
- [Markov perfect equilibrium of a dynamic oligopoly](markov-perfect-equilibrium-of-dynamic-oligopoly.md)
- [Existence of a stationary distribution](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)

## Proof depends on

- [Markov perfect equilibrium of a dynamic oligopoly](markov-perfect-equilibrium-of-dynamic-oligopoly.md)
- [Existence of a stationary distribution](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/exists-stationary.md)
- [Occupation strong law for a finite irreducible Markov chain](../../../../Probability/markov-chains/convergence-theorem-for-finite-markov-chains/occupation-strong-law-for-a-finite-irreducible-markov-chain.md)

## Sources

- Richard Ericson and Ariel Pakes, "Markov-Perfect Industry Dynamics: A Framework for Empirical Work", *The Review of Economic Studies* 62(1):53–82, 1995, [doi:10.2307/2297841](https://doi.org/10.2307/2297841), Section III, Theorem 2 (p. 68) and Appendix Lemmas 6–8 (pp. 80–81).
