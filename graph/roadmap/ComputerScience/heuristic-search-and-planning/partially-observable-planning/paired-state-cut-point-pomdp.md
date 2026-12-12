# The paired-state POMDP for a strict cut-point

Let $P$ be a probabilistic finite automaton with states $Q$, alphabet $A$, transition distributions $\delta(q,a)$, initial state $q_0$, and accepting states $F$. Chatterjee and Chmelík's strict-emptiness construction has two copies $(q,1)$ and $(q,0)$ of each state, two test outcomes $g$ and $b$, and a losing absorbing state. All states have the same observation. The initial state is $(q_0,1)$.

In addition to the letters of $A$, there are two fresh actions, called *step* and *test* here. The transitions are:

- From $(q,1)$, **step** goes to $(q,0)$.
- From $(q,0)$, a letter $a\in A$ draws $q'$ from $\delta(q,a)$ and goes to $(q',1)$.
- From $(q,0)$, **test** goes to $g$ if $q\in F$ and to $b$ otherwise. A second **test**, from either outcome, returns to $(q_0,1)$.
- Every other action goes to the losing state, which absorbs all actions.

Rewards depend only on the current state. The states $(q,1)$ and $g$ pay $1$; $(q,0)$, $b$, and the losing state pay $0$.

## Depends on

- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/regular-languages/automata-and-expressions/weighted-automata-and-rational-series/probabilistic-automata-and-cut-point-languages.md)
- [Finite POMDPs](finite-pomdps.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and M. Chmelík, [*POMDPs under probabilistic semantics*](https://doi.org/10.1016/j.artint.2014.12.009), Artificial Intelligence 221 (2015), 46–72. [Full version, arXiv:1308.4846v1](https://arxiv.org/abs/1308.4846v1), §4, “Reduction,” transition list and reward assignment immediately before Lemma 17; **step** and **test** are the paper's `$` and `#`, respectively.
