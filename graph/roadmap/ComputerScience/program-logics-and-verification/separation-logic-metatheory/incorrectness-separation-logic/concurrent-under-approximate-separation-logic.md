# Concurrent under-approximate separation logic

*Concurrent under-approximate separation logic* extends local under-approximate bug reasoning to shared-memory concurrent programs via a parametric *Views* framework, instantiable to data-race detection, deadlock detection, and concurrent memory-safety bugs.

Parameterize the logic by a commutative partial monoid of *views* $(M, \bullet, u)$ with a concretization map $\lfloor \cdot \rfloor : M \to \mathcal{P}(\Sigma)$ into concrete machine states (extended heaps together with thread-local stores, locksets, or access histories). An under-approximate concurrent triple $[p]\, C\, [\varepsilon : q]$ over views $p, q \in M$ asserts that every concrete state in $\lfloor q \rfloor$ is reachable from some state in $\lfloor p \rfloor$ via an interleaved execution of $C$ terminating with outcome $\varepsilon \in \{\mathrm{ok}, \mathrm{er}\}$.

The parallel composition rule mirrors concurrent separation logic while preserving under-approximate reachability:

$$\frac{[p_1]\, C_1\, [\varepsilon_1 : q_1] \qquad [p_2]\, C_2\, [\varepsilon_2 : q_2]}{[p_1 \bullet p_2]\, C_1 \parallel C_2\, [\varepsilon_1 \sqcup \varepsilon_2 : q_1 \bullet q_2]},$$

provided the view composition $\bullet$ ensures that witnessed executions of $C_1$ and $C_2$ compose into a valid interleaved execution without interference invalidating their preconditions (for example, by tracking disjoint resource ownership, non-interfering atomic traces, or conflicting unsynchronized accesses).

## Depends on

- [Incorrectness separation logic triples and rules](incorrectness-separation-logic-triples-and-rules.md)
- [Soundness of concurrent separation logic](../../concurrency-logics/soundness-of-concurrent-separation-logic.md)

## Proof depends on

None.

## Sources

- T. Dinsdale-Young, L. Birkedal, P. Gardner, M. Parkinson and H. Yang, "Views: Compositional Reasoning for Concurrent Programs", *Proceedings of POPL 2013*, ACM, 2013, pp. 287–300, [DOI 10.1145/2429069.2429104](https://doi.org/10.1145/2429069.2429104), Sections 2–4.
- F. Ascari, R. Bruni, R. Gori and F. Ranzato, "Sufficient Incorrectness Logic: SIL and Separation SIL", *Proceedings of the ACM on Programming Languages* 9(POPL), 2025, Article 18, [DOI 10.1145/3704854](https://doi.org/10.1145/3704854), Sections 2 and 6.
