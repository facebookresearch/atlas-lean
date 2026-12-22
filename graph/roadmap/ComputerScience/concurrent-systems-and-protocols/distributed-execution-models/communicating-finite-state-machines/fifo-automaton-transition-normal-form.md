# Transition normal form for FIFO automata

Given a FIFO automaton, introduce a fresh state $u_t$ for each transition $t=(q,\lambda,q')$, with all the $u_t$ distinct from one another and from the original states. Replace each $t$ by the two transitions $(q,\varepsilon,u_t)$ and $(u_t,\lambda,q')$, retaining no original transitions. Keep the original message alphabet and the original initial and final states. The resulting automaton has no transition from a state to itself. At each state, either every outgoing transition is silent (including the case of no outgoing transitions), or there is exactly one outgoing transition and it is non-silent. The two automata realize the same set of words over the alphabet of enqueue and dequeue action labels: for each accepting run, read its transition labels in order and delete the silent labels.

## Depends on

- [FIFO automaton with empty-queue acceptance](fifo-automaton.md)

## Proof depends on

None.

## Sources

- Cinzia Di Giusto, Davide Ferré, Étienne Lozes and Nicolas Nisse, "Weakly Synchronous Systems with Three Machines Are Turing Powerful", Reachability Problems (RP 2023), LNCS 14235, 2023, doi:10.1007/978-3-031-45286-4_3; arXiv:2308.10578v1, Section 4, p. 9, and Appendix B, p. 16.
