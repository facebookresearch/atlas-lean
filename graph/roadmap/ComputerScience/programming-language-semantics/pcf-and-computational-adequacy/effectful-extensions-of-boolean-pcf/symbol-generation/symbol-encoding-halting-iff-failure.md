# The symbol encoding reaches failure exactly on halting

Let $P$ be any two-counter program in the domain of the symbol encoding, and let $P^\dagger$ be its translated program. Then

$$
\begin{aligned}
&\text{some finite run of }P\text{ from }(0,0,0)\text{ ends at a halt label}\\
&\qquad\Longleftrightarrow\quad P^\dagger\longrightarrow^*\mathbf{fail}.
\end{aligned}
$$

The three initial zeros specify the instruction label and both counter contents. Neither counter has to be zero at the end. The machine run may have length zero if the initial instruction is halt. On the program side the reduction uses call by value, with an existential choice of fresh labels.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Encoding two counters by generated symbols](two-counter-symbol-encoding.md)
- [Call-by-value reduction with symbol generation](symbol-generation-reduction.md)
- [Reachability for Boolean PCF with symbol generation](symbol-generation-reachability.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.2, Definitions 2.2–2.3, p. 4 (runs and halting), and §3.3, p. 9 (equivalence immediately before Theorem 3.2). The arXiv listing (read 20 December 2026) states the paper was published as [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
