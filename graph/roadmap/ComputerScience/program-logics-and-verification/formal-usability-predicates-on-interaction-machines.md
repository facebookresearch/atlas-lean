# Formal usability predicates on interaction machines

This node collects usability predicates on a finite interaction machine (states, initial state, actions, transitions, display map), each
with its quantifiers fixed for nondeterministic machines.

## Expansion

The action-matrix definition gives state-to-state reachability for total deterministic machines. The run-endpoint lemma connects matrix witnesses to paths when proving results about that relation. The remaining expansion has separate pages for:

1. **Graph predicates.** Define reachability of every state from the designated initial state, strong connectivity, and absence of dead ends, including path and enabled-transition conventions for nondeterministic machines.
2. **Undo.** Define return to the prior state after an enabled action at every reachable state. For nondeterministic machines, distinguish existence of a return path from existence of a strategy that guarantees return against every resolution of nondeterminism.
3. **Observation predicates.** Define predictability as a bisimulation-style condition on states with equal displays and their future observable behavior. Define mode visibility as the requirement that the mode be a function of the display.
4. **Decidability and implications.** Prove decidability of each predicate on finite machines. State and prove implications separately, including that reachability of every state from the initial state together with undo for every action implies strong connectivity in the deterministic case.

## Depends on

- [Interactive device state machines](interactive-device-state-machines.md)
- [Modes of an interactive device](interactive-devices/device-modes.md)
- [State-to-state reachability by action matrices](deterministic-interface-reachability.md)

## Proof depends on

- [Action-matrix products compute deterministic run endpoints](action-products-compute-run-endpoints.md)

## Sources

- Formal methods in HCI (chapter) — Alan Dix (hcibook.com author page). <https://www.hcibook.com/alan/papers/formal-chapter-95/> Background reference.
- User Interface Design With Matrix Algebra — Harold Thimbleby, ACM TOCHI 2004 (CiteSeerX). <https://citeseerx.ist.psu.edu/document?doi=f5f87ecf5b9482b065e01f3eb0758ed7dfdd7882&repid=rep1&type=pdf> Background reference.
- Formal Verification of Medical Device User Interfaces Using PVS. <https://rd.springer.com/content/pdf/10.1007/978-3-642-54804-8_14.pdf> Background reference.
