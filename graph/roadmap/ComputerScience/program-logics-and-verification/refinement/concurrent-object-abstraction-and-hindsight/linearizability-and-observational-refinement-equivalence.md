# Linearizability and observational refinement equivalence

For concurrent objects used by multi-threaded clients that can communicate through shared client-side variables (while respecting encapsulation of the object's internal state), a concurrent implementation $L_1$ is linearizable with respect to an atomic sequential specification $L_2$ if and only if $L_1$ observationally refines $L_2$.

Let $\mathcal{P}_{\mathrm{comm}}$ be the class of encapsulated concurrent clients whose threads may read and write shared client variables outside the library's private heap. Then:

$$L_1 \text{ is linearizable with respect to } L_2 \iff \forall P \in \mathcal{P}_{\mathrm{comm}},\; \mathrm{Obs}(P[L_1]) \subseteq \mathrm{Obs}(P[L_2]).$$

In the forward direction, any linearizable history of $L_1$ admits a real-time-order-preserving linearization whose method invocations and returns align with an execution of $P[L_2]$ preserving all inter-thread client communication. In the converse direction, a client that timestamps method calls via shared client registers exposes any violation of real-time ordering, showing that linearizability is both sound and complete for observational refinement (whereas for non-communicating threads, weaker sequential consistency suffices).

## Depends on

- [Observational refinement of concurrent objects](observational-refinement-of-concurrent-objects.md)
- [Linearizable histories](../../../concurrent-systems-and-protocols/linearizability/linearizable.md)

## Proof depends on

- [Observational refinement of concurrent objects](observational-refinement-of-concurrent-objects.md)
- [Linearizable histories](../../../concurrent-systems-and-protocols/linearizability/linearizable.md)

## Sources

- H. Liang and X. Feng, "Modular Verification of Linearizability with Non-Fixed Linearization Points", *Proceedings of PLDI 2013*, ACM, 2013, pp. 459–470, [DOI 10.1145/2491956.2462189](https://doi.org/10.1145/2491956.2462189), Section 2.
- A. Turon, J. Thamsborg, A. Ahmed, L. Birkedal and D. Dreyer, "Logical Relations for Fine-Grained Concurrency", *Proceedings of POPL 2013*, ACM, 2013, pp. 343–356, [DOI 10.1145/2429069.2429111](https://doi.org/10.1145/2429069.2429111), Section 3.
