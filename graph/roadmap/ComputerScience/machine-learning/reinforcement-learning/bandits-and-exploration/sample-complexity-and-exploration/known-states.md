# Known states of a Markov decision process

Let a Markov decision process have finitely
many states and actions, either of which may be empty. Let $n(i, a)$ be a natural number for
every state $i$ and action $a$, the number of times action $a$ has been executed from state $i$,
and let $m$ be a natural number, the visit threshold. A state $i$ is known when $n(i, a) \ge m$
for every action $a$; this is the finite set of known states. With no actions every state is
known, whatever the threshold; with no states the set is empty.

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, Definition 8 (p. 222), which takes the one threshold $m_{\mathrm{known}}$ of their Eq. (35).
