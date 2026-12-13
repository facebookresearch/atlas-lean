# The good–bad POMDP for a value-one test

Let $P$ be a probabilistic finite automaton with states $Q$, alphabet $A$, initial state $q_0$, transition distributions $\delta(q,a)$, and accepting states $F$. The value-one construction of Chatterjee and Chmelík keeps $Q$, $q_0$, and the letter transitions on $Q$. It adds states $g$ (good), $b$ (bad), and a losing absorbing state. All states give the same observation.

There are two fresh actions in addition to $A$. From $q\in Q$, **test** goes to $g$ if $q\in F$, and to $b$ otherwise. From either $g$ or $b$, **wait** leaves the state unchanged and **test** returns to $q_0$. Every unspecified action goes to the losing state, which absorbs all actions. The state reward is $1$ at $g$ and $0$ everywhere else; the controller does not observe which outcome the test reached.

## Depends on

- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Finite POMDPs](finite-pomdps.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and M. Chmelík, [*POMDPs under probabilistic semantics*](https://doi.org/10.1016/j.artint.2014.12.009), Artificial Intelligence 221 (2015), 46–72. [Full version, arXiv:1308.4846v1](https://arxiv.org/abs/1308.4846v1), §5, “Reduction,” Figure 6 and the transition and reward assignments before Lemma 20; **test** and **wait** are the paper's `$` and `#`, respectively.
