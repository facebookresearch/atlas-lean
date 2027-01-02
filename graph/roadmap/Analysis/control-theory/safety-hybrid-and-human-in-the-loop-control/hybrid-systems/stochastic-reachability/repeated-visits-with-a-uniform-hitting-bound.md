# Repeated visits with a uniform hitting bound

Let $K$ be a Markov kernel on a measurable space $S$. Write $P_\mu$ for the path law with initial probability $\mu$, and $F B$ for the event that some state, including the initial one, belongs to $B$. For measurable $A,B\subseteq S$, suppose there is $p>0$ such that $P_\nu(F B)\ge p$ for every probability law $\nu$ concentrated on $A$. For every initial law $\mu$, the event of visiting $A$ infinitely often without ever visiting $B$ has probability zero.

## Depends on

- [A probability law at every input](../../../../../Probability/kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Markov chain path measure](../../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Lévy's upward theorem](../../../../../Probability/martingales/levy-s-upward-theorem/levy-upward-theorem.md): apply it to the indicator of eventual hitting and the increasing history of the run.

## Expansion

Identify the conditional hitting probabilities at visits using the Markov property. On paths that avoid the target, their almost-sure limit must vanish. The bound concerns eventual visits, with no uniform time horizon assumed.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §2.1, Definitions 2.1–2.2, p. 152; §2.2, Lemma 2.7, p. 154.
- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2009.13152v2), full version of 10 January 2022, Appendix B, Proposition 16, p. 24, and proof of Lemma 3, pp. 25–26 (Lévy limit for the run filtration).
