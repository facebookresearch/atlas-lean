# Observational refinement of concurrent objects

A concurrent object library $L_1$ *observationally refines* a specification library $L_2$ (written $L_1 \preceq_{\mathrm{obs}} L_2$) if, for every concurrent client program $P$ interacting with the library solely through its public methods, every observable behavior produced by running $P[L_1]$ can also be produced by running $P[L_2]$.

Let $\mathcal{P}$ be the class of well-formed multi-threaded client programs whose threads share only the library interface (and optionally client-owned memory disjoint from the library's internal state), and let $\mathrm{Obs}(P[L])$ denote the set of observable client outcomes (such as sequences of I/O events or final values of client variables across all fair or arbitrary interleavings). Then:

$$L_1 \preceq_{\mathrm{obs}} L_2 \iff \forall P \in \mathcal{P},\; \mathrm{Obs}(P[L_1]) \subseteq \mathrm{Obs}(P[L_2]).$$

When $L_2$ executes each method atomically according to a sequential specification, observational refinement formalizes the intuitive guarantee that clients cannot distinguish the fine-grained concurrent implementation $L_1$ from a coarse-grained atomic object.

## Depends on

- [Linearizable histories](../../../concurrent-systems-and-protocols/linearizability/linearizable.md)

## Proof depends on

None.

## Sources

- A. Turon, J. Thamsborg, A. Ahmed, L. Birkedal and D. Dreyer, "Logical Relations for Fine-Grained Concurrency", *Proceedings of POPL 2013*, ACM, 2013, pp. 343–356, [DOI 10.1145/2429069.2429111](https://doi.org/10.1145/2429069.2429111), Sections 2–3.
- M. P. Herlihy and J. M. Wing, "Linearizability: A Correctness Condition for Concurrent Objects", *ACM Transactions on Programming Languages and Systems* 12(3), 1990, pp. 463–492, [DOI 10.1145/78969.78972](https://doi.org/10.1145/78969.78972), Sections 2–3.
