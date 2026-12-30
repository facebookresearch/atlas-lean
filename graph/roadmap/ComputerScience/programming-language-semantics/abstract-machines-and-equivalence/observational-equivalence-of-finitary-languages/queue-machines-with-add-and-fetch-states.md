# Queue machines with add and fetch states

A *queue machine* has a finite alphabet $\Sigma$, a finite state set partitioned as $Q=Q_{\mathrm{add}}\sqcup Q_{\mathrm{fetch}}\sqcup F$, an initial state $q_0\in Q$, and transition functions $\delta_{\mathrm{add}}:Q_{\mathrm{add}}\to Q\times\Sigma$ and $\delta_{\mathrm{fetch}}:Q_{\mathrm{fetch}}\times\Sigma\to Q$. The states in $F$ are final.

A configuration is a pair $(q,w)$ of a state and a word $w\in\Sigma^*$, the content of a queue with its front at the left. There are the following steps, and no others:

- if $q\in Q_{\mathrm{add}}$ and $\delta_{\mathrm{add}}(q)=(q',a)$, then $(q,w)\to(q',wa)$;
- if $q\in Q_{\mathrm{fetch}}$ and $w=au$ with $a\in\Sigma$, then $(q,w)\to(\delta_{\mathrm{fetch}}(q,a),u)$.

So every configuration has at most one step, and a machine in a fetch state with an empty queue is stuck. The machine *halts with an empty queue* if the run from $(q_0,\varepsilon)$ reaches a configuration $(q,\varepsilon)$ with $q\in F$.

## Depends on

None.

## Related topics

- [Deterministic channel machines](../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/metric-temporal-logic-and-mitl-synthesis/deterministic-channel-machines.md), whose halting state may be reached with any content of the channel

## Expansion

Compare the definition with the queue machines that the article cited below uses for Q-machines.

## Sources

- Conrad Cotton-Barratt, David Hopkins, Andrzej S. Murawski and C.-H. Luke Ong, *Fragments of ML Decidable by Nested Data Class Memory Automata*, FoSSaCS 2015, pp. 249–263; arXiv:1501.04511v1, Appendix C.1, “Q-Stores”: background, for the states and the transition functions.
- The definition in this form is given here.
