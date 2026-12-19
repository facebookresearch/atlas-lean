# Reachability tests for a stochastic hybrid system

For a stochastic hybrid system on $S$, an initial probability law $\mu$ and a measurable target $B\subseteq S$, let $P_\mu$ be the path measure for its mixed-step kernel. Write $F B=\{(s_i)_{i\ge 0}:\exists i\ge 0,\ s_i\in B\}$ and $r_\mu(B)=P_\mu(F B)$. This tests the initial state and states after whole mixed steps, not intermediate points along a flow.

The two qualitative tests ask separately whether $r_\mu(B)=1$ and whether $r_\mu(B)=0$. For rational $p$ and rational $\epsilon>0$, the approximate quantitative test asks whether $|r_\mu(B)-p|<\epsilon$.

## Depends on

- [Mixed steps of a stochastic hybrid system](mixed-steps-of-a-stochastic-hybrid-system.md)
- [Markov chain path measure](../../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-path-measure.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- P. Bouyer, T. Brihaye, M. Randour, C. Rivière and P. Vandenhove, [*Decisiveness of Stochastic Systems and its Application to Hybrid Models*](https://arxiv.org/abs/2001.04347v2), GandALF 2020, EPTCS 326, §2.1, Definitions 2.1–2.2 and the run semantics between them, p. 152; §3.1, Definition 3.5, p. 158.
