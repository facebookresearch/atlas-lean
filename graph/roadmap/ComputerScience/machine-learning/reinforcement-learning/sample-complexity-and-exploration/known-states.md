# Known states of a Markov decision process

Let a Markov decision process have finitely
many states and actions. Let $n(i, a)$ be a natural number for every state $i$ and action $a$, the
number of times action $a$ has been executed from state $i$, and let $m$ be a natural number, the
visit threshold. A state $i$ is known when $n(i, a) \ge m$ for every action $a$; this is the
finite set of known states.

## Sources

- M. Kearns and S. Singh, "Near-Optimal Reinforcement Learning in Polynomial Time", *Machine Learning* 49 (2002), 209–232, Definition 8. Their E3 algorithm uses one threshold $m_{\mathrm{known}}$, chosen large enough that, with high probability, the empirical transition probabilities and payoff mean of every known state meet the accuracy of their Lemma 5; the definition here applies to every threshold $m$.
