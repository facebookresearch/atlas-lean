# Machine halting corresponds to reaching the error command

For every two-register Minsky program $P$ with the explicit halt convention of [Encoding two counters by exception payloads](exception-machine-encoding.md), let $T(P)$ be the expression defined there, which starts at label $0$ with both registers zero. Then

$$
T(P)\longrightarrow^*\mathbf{fail}
\quad\Longleftrightarrow\quad
\exists i,a,b,\quad (0,0,0)\longrightarrow_P^*(i,a,b)\ \text{ and }\ P(i)=\mathbf{halt}.
$$

On the left the steps are those of Boolean PCF with exceptions. On the right $i$ ranges over labels, $a,b$ over natural register contents, and the steps are instructions of $P$. Both stars denote reflexive transitive closure. In particular, if the initial label is a halt, the machine needs no steps.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Encoding two counters by exception payloads](exception-machine-encoding.md)
- [Call-by-value reduction of Boolean PCF with exceptions](exception-reduction.md)
- [Reachability for Boolean PCF with exceptions](exception-reachability.md)
- [Multi-step reduction](steps.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.2, Definitions 2.2–2.3, p. 4 (initial configuration and halting), and §3.1, p. 5, final paragraph of the proof of Theorem 3.1 before Remark 3.1 (the equivalence). The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 18 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
