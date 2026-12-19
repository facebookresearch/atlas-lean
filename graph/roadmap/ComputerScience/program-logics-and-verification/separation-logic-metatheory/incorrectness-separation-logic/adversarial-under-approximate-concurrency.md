# Adversarial under-approximate concurrency

*Adversarial under-approximate concurrency* generalizes concurrent incorrectness reasoning beyond interference-free ownership partitioning by recording explicit finite traces of thread and environment steps, allowing compositional proof of data-dependent concurrency bugs that require specific adversarial interleavings.

Rather than summarizing a thread solely by initial and final states, a trace-based under-approximate specification $[P]\, C\, [\varepsilon : Q]$ ranges over finite symbolic *interaction traces* $\tau$ alternating between program actions and environment actions on shared memory locations. Two thread trace sets $T_1$ and $T_2$ compose in parallel ($T_1 \parallel T_2$) by matching each thread's assumed environment steps against the other thread's actual program steps along a compatible interleaving.

Because every trace in the composed under-approximation corresponds to a concrete realizable schedule—including schedules where an adversarial thread mutates shared state between a check and a use (TOCTOU bugs) or triggers racy corruption—trace-based under-approximate concurrency captures inter-thread bug patterns that purely state-based disjoint-concurrency rules cannot express.

## Depends on

- [Concurrent under-approximate separation logic](concurrent-under-approximate-separation-logic.md)

## Proof depends on

None.

## Sources

- R. Bruni, R. Giacobazzi, R. Gori and F. Ranzato, "Correctness and Incorrectness Program Logics from Abstract Interpretation", *Journal of the ACM* 70(2), 2023, Article 15, [DOI 10.1145/3582267](https://doi.org/10.1145/3582267), Sections 5–6.
- T. Dinsdale-Young, L. Birkedal, P. Gardner, M. Parkinson and H. Yang, "Views: Compositional Reasoning for Concurrent Programs", *Proceedings of POPL 2013*, ACM, 2013, pp. 287–300, [DOI 10.1145/2429069.2429104](https://doi.org/10.1145/2429069.2429104), Section 5.
