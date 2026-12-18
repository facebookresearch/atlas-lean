# The chase of the machine-simulating rule set on a configuration database

On the database that encodes a configuration, every fair restricted chase sequence of the rule set $R_M$ is finite exactly when no run of the machine from that configuration visits the designated state infinitely often.

**Theorem.** Let $M$ be a [machine](non-recurrence-through-a-machine-state.md) with a designated state $q_r$, let $R_M$ be its [rule set with emergency brakes](rule-set-simulating-a-machine.md), and let $\rho$ be any configuration of $M$, with database $D_\rho$. Every [restricted chase sequence](restricted-chase-sequences.md) of $\langle R_M, D_\rho \rangle$ is finite if and only if every run of $M$ on $\rho$ visits $q_r$ only finitely many times.

## Depends on

- [Non-recurrence of a nondeterministic Turing machine through a state](non-recurrence-through-a-machine-state.md), for configurations and runs
- [The rule set that simulates a machine with emergency brakes](rule-set-simulating-a-machine.md), for $R_M$ and $D_\rho$
- [Restricted chase sequences and their termination](restricted-chase-sequences.md)

## Proof depends on

- [Infinite chase sequences of the machine-simulating rule set contain recurring chains of state atoms](state-atom-chains-in-infinite-chase-sequences.md)

## Expansion

*From a recurring run to an infinite chase sequence.* A fact set has a *wild frontier* of a configuration $\langle n, t, p, q \rangle$ overseen by a term $w$ (Definition 17) when $\mathsf{Real}(w)$ is not in it and it contains terms $x_1, \dots, x_{n+1}$ with the atoms $\mathsf R(x_i, x_{i+1}, w)$ and the symbol atoms of $t(i)$ at $x_i$ for $i \le n$, the atoms $\mathsf q(x_p, w)$, $\mathsf{End}(x_{n+1}, w)$ and $\mathsf{\sqcup}(x_{n+1}, w)$, and $\beta(x_i, w)$ for $i \le n + 1$, and every other atom whose first argument is some $x_i$ has $w$ as its second argument; $D_\rho$ has a wild frontier of $\rho$ overseen by $w_1$. A wild frontier of $\rho$ extends by a restricted derivation to a wild frontier of any configuration reachable from $\rho$ in one step, overseen by the same term when $\rho$ is not in state $q_r$ and by a fresh one otherwise (Proposition 18). Lemma 19 concatenates these derivations along a run that visits $q_r$ infinitely often, applying the brake rules late enough, into an infinite fair chase sequence; the source writes this construction out for runs on the empty word and $D_\varepsilon$.

*From an infinite chase sequence to a recurring run.* Lemma 22 states, for every configuration $\rho$, that if the restricted chase does not terminate on $\langle R_M, D_\rho \rangle$, then some run of $M$ on $\rho$ visits $q_r$ infinitely often. Its proof follows the chain of state atoms of Lemma 21 and the configurations attached to state atoms (Definition 45), using the consistency of the atoms associated with a state atom with its configuration (Definitions 44 and 46 and Proposition 47).

A good expansion gives pages to wild frontiers with Proposition 18, to Lemmas 19 and 22, and to Definitions 44 to 46 with Proposition 47.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Proposition 16 in Section 4 ("Knowledge base termination"), with Definition 17, Proposition 18 and Lemmas 19 and 22 there, and Definitions 44 to 46 and Proposition 47 in the appendix, in the numbering of that version.
