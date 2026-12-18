# Reachability for Boolean PCF with symbol generation is undecidable

**Theorem.** Reachability of $\mathbf{fail}$ for closed $\mathrm{BPCF}_{\mathrm{sym}}$ programs of result type $\mathbf{unit}$ or $\mathbf{bool}$ is undecidable. In the coding of the reachability problem, this means that no multi-stack machine decides the set of codes of programs $M$ for which $M\longrightarrow^*\mathbf{fail}$.

The language has recursion and a single symbol type $\mathbf{sym}$. The generator produces a fresh symbol and the equality test compares symbols only. The theorem imposes no bound on the order of function types.

## Depends on

- [Boolean PCF with symbol generation](boolean-pcf-with-symbol-generation.md)
- [Reachability for Boolean PCF with symbol generation](symbol-generation-reachability.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) (only the undecidability of halting from zero counters)
- [Encoding two counters by generated symbols](two-counter-symbol-encoding.md)
- [The symbol encoding reaches failure exactly on halting](symbol-encoding-halting-iff-failure.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

This page becomes ready once these proof prerequisites have pages backed by read sources:

- Halting from $(0,0,0)$ is undecidable for the programs of [Two-register Minsky programs and finite-run reachability](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) that lie in the domain of [Encoding two counters by generated symbols](two-counter-symbol-encoding.md), under a fixed computable coding of those programs. [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md) states this only for an unspecified two-counter model, is itself still to expand and gives no locator. The source recalls the fact after Definition 2.3 (§2.2, p. 4) with a citation.
- The map sending such a program $P$ to the code of $P^\dagger$ is computable, so that [The symbol encoding reaches failure exactly on halting](symbol-encoding-halting-iff-failure.md) gives a many-one reduction as in [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md).

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.1, Definition 2.1, p. 3 (reachability), §2.2, p. 4, after Definition 2.3 (undecidability of the machine problem), and §3.3, pp. 8–9, Theorem 3.2 and the reduction preceding it (symbol generation). The [version record](https://arxiv.org/abs/2411.06086v2) lists the journal edition, [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
