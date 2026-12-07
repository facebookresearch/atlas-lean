# The posterior belief state is a Markov sufficient statistic

In a finite POMDP, the Bayes posterior belief $b_t(s) = \Pr(S_t = s \mid H_t)$ satisfies all three axioms of an information state, turning the partially observable history process into a controlled Markov process on the simplex $\Delta(S)$.

Let $(S, A, O, P, Z, r, b_0)$ be a finite POMDP, and define the belief sequence recursively by $b_0$ at $t = 0$ and $b_{t+1} = \tau(b_t, a_t, o_{t+1})$ whenever $\Pr(o_{t+1} \mid b_t, a_t) > 0$.

Then the belief map $h_t \mapsto b_t \in \Delta(S)$ is an **exact information state** for the POMDP: for every policy $\pi$, every time $t \ge 0$, every history $h_t$ occurring with positive probability, and every action $a \in A$:

1. **Posterior identity.** $b_t(s) = \Pr(S_t = s \mid H_t = h_t)$ for all $s \in S$.
2. **Expected reward.** $\mathbb{E}[r(S_t, a) \mid H_t = h_t, A_t = a] = \sum_{s \in S} b_t(s)\, r(s, a) =: \rho(b_t, a)$.
3. **Controlled Markov property.** For every Borel subset $E \subseteq \Delta(S)$,

$$
\Pr(b_{t+1} \in E \mid H_t = h_t, A_t = a) = \sum_{\{o \in O : \Pr(o \mid b_t, a) > 0,\; \tau(b_t, a, o) \in E\}} \Pr(o \mid b_t, a),
$$

which depends on $h_t$ solely through $b_t$.

## Depends on

- [Information states and recursive sufficient statistics for POMDPs](information-state-and-belief-sufficiency-for-pomdps.md)
- [Belief MDP equivalence (finite horizon)](../../../heuristic-search-and-planning/partially-observable-planning/belief-mdp-equivalence.md)
- [HMM filtering is POMDP belief update](../../probabilistic-graphical-models/hmm-filtering-is-pomdp-belief-update.md)

## Proof depends on

- [Information states and recursive sufficient statistics for POMDPs](information-state-and-belief-sufficiency-for-pomdps.md)
- [Belief update](../../../heuristic-search-and-planning/partially-observable-planning/belief-update.md)
- [HMM filtering is POMDP belief update](../../probabilistic-graphical-models/hmm-filtering-is-pomdp-belief-update.md)

## Sources

- K. J. Åström, *Optimal control of Markov processes with incomplete state information*, Journal of Mathematical Analysis and Applications 10(1) (1965), 174–205, Section 4. <https://doi.org/10.1016/0022-247X(65)90154-X>
- R. D. Smallwood and E. J. Sondik, *The optimal control of partially observable Markov processes over a finite horizon*, Operations Research 21(5) (1973), 1071–1088, Section 2. <https://doi.org/10.1287/opre.21.5.1071>
