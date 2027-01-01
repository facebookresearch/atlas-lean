# The POMDP of a probabilistic automaton for the threshold 1/2

Let $\mathcal{A}$ be a [probabilistic automaton](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md) over a finite alphabet $A$, with set of states $Q$, initial state $q_0$, set of accepting states $F$ and, for each letter $a$, transition matrix $M_a$. Its threshold POMDP $G_{\mathcal{A}}$ is the following [POMDP with a reward function](pomdp-limit-average-objectives.md), in which all states have one and the same observation.

- States: the pairs $(q, 1)$ and $(q, 0)$ for $q \in Q$, and three further states $\mathit{good}$, $\mathit{bad}$ and $\mathit{lose}$. The initial state is $(q_0, 1)$.
- Actions: the letters of $A$ and two new actions $\mathsf{d}$ and $\mathsf{h}$.
- Transitions: the action $\mathsf{d}$ leads from $(q, 1)$ to $(q, 0)$. A letter $a$ leads from $(q, 0)$ to $(q', 1)$ with probability $M_a(q, q')$. The action $\mathsf{h}$ leads from $(q, 0)$ to $\mathit{good}$ if $q \in F$ and to $\mathit{bad}$ if $q \notin F$, and from $\mathit{good}$ and from $\mathit{bad}$ to $(q_0, 1)$. Every other pair of a state and an action leads to $\mathit{lose}$: a letter or $\mathsf{h}$ in a state $(q, 1)$, the action $\mathsf{d}$ in a state $(q, 0)$, a letter or $\mathsf{d}$ in $\mathit{good}$ or $\mathit{bad}$, and every action in $\mathit{lose}$.
- Rewards depend only on the current state: the reward is $1$ in the states $(q, 1)$ and in $\mathit{good}$, and $0$ in the states $(q, 0)$, in $\mathit{bad}$ and in $\mathit{lose}$.

## Depends on

- [Probabilistic automata and cut-point languages](../../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Almost-sure winning for limit-average objectives in POMDPs](pomdp-limit-average-objectives.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and M. Chmelík, *POMDPs under probabilistic semantics*, Artificial Intelligence 221 (2015), 46–72, doi:[10.1016/j.artint.2014.12.009](https://doi.org/10.1016/j.artint.2014.12.009) (not read; unverified); read in arXiv:1308.4846v1: §4, the probabilistic automata and their strict emptiness problem, p. 23, and the reduction, p. 24, with Figure 5, p. 25, where the new actions are written as a dollar sign (our $\mathsf{d}$) and a hash sign (our $\mathsf{h}$), the losing absorbing state with reward $0$ is left implicit, and the rewards are given on states. <https://arxiv.org/abs/1308.4846v1>
