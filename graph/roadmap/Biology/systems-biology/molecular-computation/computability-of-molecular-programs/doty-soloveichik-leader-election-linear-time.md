# Doty-Soloveichik theorem: stable leader election in population protocols requires linear time

Any population protocol with a constant number of states that stably elects a unique leader from a uniform initial population needs expected parallel time linear in the population size.

Let a population protocol have a finite state set $Q$ independent of the population size $n$, transitions on ordered pairs of agents chosen uniformly at random at each step, and parallel time equal to the number of interactions divided by $n$. Let the initial configuration consist of $n$ agents in a common initial state, and let a leader-election protocol stably reach configurations with exactly one agent in a leader state $\ell\in Q$ from which the number of leaders remains one forever.

**Theorem (Doty and Soloveichik, 2018).** Under the hypotheses above, there is a constant $c>0$ depending only on the protocol such that for all sufficiently large $n$ the expected parallel time to reach a stable configuration with a single leader is at least $c\,n$:

$$
\mathbb E\bigl[T_{\mathrm{stab}}(n)\bigr]\ \ge\ c\,n\qquad\text{for all }n\ge n_0 .
$$

More generally, constant-state protocols cannot stably produce a configuration with exactly one copy of a species in sublinear time; protocols whose state count grows with $n$ evade the bound.

## Depends on

None.

## Proof depends on

- [Kurtz's law of large numbers for stochastic mass-action kinetics](../../../../Chemistry/chemical-kinetics/kurtz-s-law-of-large-numbers-for-reaction-networ/tendsto-measure-deviation-mass-action.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Random scheduler, parallel time and stable leader election.
2. Density lemma: from dense configurations every state producible in constant time appears in linear counts with high probability.
3. Surgery argument eliminating the last transition that produces or removes leaders.
4. Conclusion of the linear lower bound.

## Sources

- [D. Doty and D. Soloveichik, *Stable leader election in population protocols requires linear time*, Distributed Computing 31(4) (2018), 257-271.](https://doi.org/10.1007/s00446-016-0281-z)
