# The algebraic effect encoding reaches failure exactly on halting

For every two-register program $P$ in the counter translation, use the same choice of handlers for translation and reduction. With $T(P)$ the resulting closed program of type $\mathbf{unit}$,

$$
T(P)\to^*\mathbf{fail}
\quad\Longleftrightarrow\quad
(0,0,0)\to_P^*(i,n_0,n_1)\text{ for some }i,n_0,n_1\text{ with }P(i)=\mathbf{halt}.
$$

Here $\to_P^*$ denotes a finite run of the machine, possibly empty, with arbitrary final counter values. This equivalence holds both for the two operations with shallow handlers and for the four operations with deep handlers.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Encoding two counters by algebraic operations](counter-translation.md)
- [Boolean PCF with algebraic operations and handlers](language.md)
- [Reduction with shallow or deep handlers](reduction.md)
- [Unit](../unit.md)
- [Programs of Boolean PCF](../is-program.md)
- [Multi-step reduction](../steps.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.2, Definitions 2.2–2.3, p. 4 (halting), §3.2.1, p. 7, final two paragraphs (shallow case), §3.2.2, p. 8, conditional reduction and conclusion before Remark 3.3 (deep case). The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 19 December 2026) confirms acceptance of the paper. Locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
