# Undecidability of reachability with symbol generation

Reachability for Boolean PCF with symbol generation is undecidable.

**Theorem.** Let $R$ be the set of yes-codes for reachability in Boolean PCF with symbol generation. No multi-stack machine decides $R$: no algorithm decides, for all closed programs of result type $\mathbf{unit}$ or $\mathbf{bool}$, with no bound on the order of function types, whether they reach $\mathbf{fail}$. The only added operations generate symbols of a single type $\mathbf{sym}$ and test two such symbols for equality.

## Depends on

- [Reachability for Boolean PCF with symbol generation](symbol-generation-reachability.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Reduction of two-counter halting to reachability with symbol generation](two-counter-halting-to-symbol-reachability.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

- Supply the remaining proof prerequisite: halting from two zero counters for the deterministic single-sink two-counter model of the reduction page is undecidable (Niskanen, Potapov and Reichert, §2, p. 73:4, before Theorem 1). This is not the question of reaching two zero counters again. With that page, the reduction and the transfer of decidability along mapping reductions give the theorem.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.1, Definition 2.1, p. 3 (reachability), and §3.3, pp. 8–9, Theorem 3.2, p. 9 (undecidability with symbol generation). The arXiv listing (read 20 December 2026) states the paper was published as [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
- R. Niskanen, I. Potapov and J. Reichert, [*Undecidability of Two-dimensional Robot Games*](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.73), MFCS 2016, LIPIcs 58, §2, p. 73:4, the definition of a deterministic two-counter machine and the halting paragraph before Theorem 1 (machine model and undecidability of halting).
