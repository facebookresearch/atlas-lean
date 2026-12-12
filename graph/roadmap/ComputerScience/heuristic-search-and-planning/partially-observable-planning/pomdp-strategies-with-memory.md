# Observation-based POMDP strategies with memory

Let a finite partially observable Markov decision process have states $S$, actions $A$, observations $O$, observation map $\gamma:S\to O$, transition distributions $\delta(s,a)$, and initial state $s_0$. Write $\mathcal D(X)$ for probability distributions on a finite or countable set $X$. An observation-based strategy gives the same distribution on the next action to histories with the same sequence of observations and past actions.

A strategy with explicit memory consists of a finite or countably infinite set $M$, an initial element $m_0\in M$, an action rule $\sigma_n:M\to\mathcal D(A)$, and a memory update $\sigma_u:M\times O\times A\to\mathcal D(M)$. From state $s$ and memory $m$, draw $a$ from $\sigma_n(m)$ and $s'$ from $\delta(s,a)$; the new memory is then drawn from $\sigma_u(m,\gamma(s'),a)$. The update uses the **new observation**, not the hidden state. The strategy is finite-memory if $M$ is finite, and pure if both rules make deterministic choices.

In §2, Chatterjee and Chmelík assume that no other state shares the observation of $s_0$, so the controller can recognize a return to $s_0$; in the reductions of §§4–5, all states instead have the same observation. Their Remark 1 represents an initial distribution supported on states with the same observation by a fresh state with a unique observation: its first transition has that distribution for every action.

## Depends on

- [Finite POMDPs](finite-pomdps.md)
- [Observation-based strategies](../../../TheoryOfComputation/omega-automata-and-games/imperfect-information-and-multiplayer-games/partial-observation-games/plays-strategies-and-winning/observation-based.md)

## Proof depends on

None.

## Sources

- K. Chatterjee and M. Chmelík, [*POMDPs under probabilistic semantics*](https://doi.org/10.1016/j.artint.2014.12.009), Artificial Intelligence 221 (2015), 46–72. [Full version, arXiv:1308.4846v1](https://arxiv.org/abs/1308.4846v1), §2, Definitions 1–2, Remark 1, and “Markov chains under finite memory strategies.”
