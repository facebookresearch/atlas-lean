# Generative-model sample bound (restricted, non-minimax)

There is a universal constant $c>0$ with the following property. Let a finite discounted MDP have nonempty state and action sets $S,A$, discount $0\leq\gamma<1$ and rewards in $[0,R_{\max}]$. For each state-action pair draw $N>0$ measurable next-state samples independently within that row, each with law $P(\cdot\mid s,a)$. Keep the rewards and use the empirical transition frequencies to form $\hat M$. For $0<\eta\leq2$ and $0<\delta<1$, suppose $N\geq c(|S|+\log(|S||A|/\delta))/\eta^2$. With probability at least $1-\delta$, every transition row has $\ell_1$ error at most $\eta$. On every outcome with this row accuracy, $\|\hat Q^*-Q^*\|_\infty\leq R_{\max}\gamma\eta/(1-\gamma)^2$. On every outcome, both $V^*(s)$ and $\hat V^*(s)$ lie in $[0,R_{\max}/(1-\gamma)]$ at every state.

## Expansion

Statement prerequisites:

- [Markov decision process](../../../../heuristic-search-and-planning/value-iteration/mdp.md)

Proof prerequisites:

- [Simulation lemma](../../simulation-lemma/stoch-value-sub-stoch-value-eq.md)

## Sources

- A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory and Algorithms* (27 June 2026), Section 2.1: Proposition 2.1 (sample size $c\lvert S \rvert \log(c \lvert S \rvert \lvert A \rvert/\delta)/((1-\gamma)^4\epsilon^2)$ per pair gives $\ell_1$ model error $(1-\gamma)^2\epsilon$ and value error $\epsilon$) with the simulation lemma, Lemmas 2.2–2.3. <https://rltheorybook.github.io/rltheorybook_ABJKS.pdf>
