# Interactive device state machines

Let $Q$ be a finite set of device states, $q_0\in Q$ the initial state and $\Sigma$ a finite alphabet of events. The device has a labelled transition relation $T\subseteq Q\times\Sigma\times Q$ and a display map $\mathrm{obs}:Q\to D$. Here $D$ is the display alphabet and $\mathrm{obs}(q)$ is what the device shows in state $q$. Different states may give the same reading.

Write $q\xrightarrow{a}r$ for $(q,a,r)\in T$: event $a$ can take the device from $q$ to $r$. For a device operated solely by user actions, these actions are the labels. In an automated device the labels can also include events that occur without a user action.

The machine is *deterministic* if for each $q\in Q$ and $a\in\Sigma$ there is at most one such $r$. The transition relation is then the graph of a partial function on $Q\times\Sigma$: an event need not be enabled in every state. At a state with no outgoing edges this condition is vacuous.

## Depends on

- [Transition systems for operational semantics](../programming-language-semantics/the-imp-language/operational-semantics-of-imp/transition-systems-for-operational-semantics.md)
- [Finite set](../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

None.

## Sources

- G. de A. Gleizer, K. Madnani and M. Mazo Jr., [*A Simpler Alternative: Minimizing Transition Systems Modulo Alternating Simulation Equivalence*](https://arxiv.org/pdf/2203.01672v1), arXiv:2203.01672v1 (2022), §2.1, PDF p. 2: finite systems with observations, initialisation at one state and determinism for enabled actions. The [arXiv listing](https://arxiv.org/abs/2203.01672) records acceptance at HSCC 2022. [Proceedings version](https://doi.org/10.1145/3501710.3519534) (not read; unverified).
- M. Heymann and A. Degani, [*Constructing Human-Automation Interfaces: A Formal Approach*](https://cdn.aaai.org/HCI/2002/HCI02-019.pdf), HCI-Aero 2002, pp. 120–121, Figures 1–2: user and automatic events and a display that hides internal states.
- Background on buttons as labels and the visible image of a state: H. Thimbleby, [*User Interface Design with Matrix Algebra*](https://harold.thimbleby.net/matrixweb/tochimat.pdf), February 2004 working paper, Appendix B, pp. 54–55 and Appendix C, pp. 57–58. Journal version, ACM Transactions on Computer-Human Interaction 11(2) (2004), pp. 181–236, §2.3 and Appendix (not read; unverified).
