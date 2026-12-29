# The POMDP of a probabilistic automaton for the value-1 problem

Let $\mathcal{A}$ be a [probabilistic automaton](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md) over a finite alphabet $A$, with set of states $Q$, initial state $q_0$, set of accepting states $F$ and, for each letter $a$, transition matrix $M_a$. Its value-1 POMDP $G'_{\mathcal{A}}$ is the following [POMDP with a reward function](pomdp-limit-average-objectives.md), in which all states have one and the same observation.

- States: the states of $Q$ and three further states $\mathit{good}$, $\mathit{bad}$ and $\mathit{lose}$. The initial state is $q_0$.
- Actions: the letters of $A$ and two new actions $\mathsf{d}$ and $\mathsf{h}$.
- Transitions: a letter $a$ leads from $q \in Q$ to $q' \in Q$ with probability $M_a(q, q')$. The action $\mathsf{d}$ leads from $q \in Q$ to $\mathit{good}$ if $q \in F$ and to $\mathit{bad}$ if $q \notin F$, and from $\mathit{good}$ and from $\mathit{bad}$ back to $q_0$. The action $\mathsf{h}$ keeps the state in $\mathit{good}$ and in $\mathit{bad}$. Every other pair of a state and an action leads to $\mathit{lose}$: the action $\mathsf{h}$ in a state of $Q$, a letter in $\mathit{good}$ or $\mathit{bad}$, and every action in $\mathit{lose}$.
- Rewards depend only on the current state: the reward is $1$ in $\mathit{good}$ and $0$ in every other state.

## Depends on

- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: §5, the reduction, pp. 27–28, with Figure 6, p. 28, where the new actions are written as a dollar sign (our $\mathsf{d}$) and a hash sign (our $\mathsf{h}$) and the rewards are given on states. <https://arxiv.org/abs/1308.4846v1>
