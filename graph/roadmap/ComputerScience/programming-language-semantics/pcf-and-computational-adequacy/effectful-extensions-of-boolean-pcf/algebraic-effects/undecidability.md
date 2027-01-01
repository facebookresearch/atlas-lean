# Reachability for Boolean PCF with algebraic effects is undecidable

Failure reachability for call-by-value Boolean PCF with recursion, algebraic operations between base types and handlers is undecidable for each of the following choices separately:

- shallow handlers with the fixed operations $Z,S$;
- deep handlers with the fixed operations $Z,S,Z',S'$.

Each displayed operation takes and returns $\mathbf{unit}$. For either choice there is no total function on binary natural numbers computed by a multi-stack machine that, on every code of an instance, returns $1$ if and only if the instance reaches $\mathbf{fail}$. In particular, the predicate on natural numbers that holds exactly at the codes of yes-instances, with every rejected code a no-instance, is not decidable by a multi-stack machine. No bound is imposed on the order of the function types in an instance.

## Depends on

- [Boolean PCF with algebraic operations and handlers](language.md)
- [Reduction with shallow or deep handlers](reduction.md)
- [Failure reachability with algebraic effects](reachability.md)
- [Base types of Boolean PCF](../base-ty.md)
- [Unit](../unit.md)
- [Types of Boolean PCF](../ty.md)
- [Programs of Boolean PCF](../is-program.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Encoding two counters by algebraic operations](counter-translation.md)
- [The algebraic effect encoding reaches failure exactly on halting](halting-iff-failure.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, Definition 2.1, p. 3 (target), §2.2, p. 4 (source of the reduction), §§3.2.1–3.2.2, pp. 7–8 (operation signatures and the two unnumbered undecidability conclusions). The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 19 December 2026) confirms acceptance of the paper. Locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
- R. Niskanen, I. Potapov and J. Reichert, [*Undecidability of Two-Dimensional Robot Games*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol058-mfcs2016/LIPIcs.MFCS.2016.73/LIPIcs.MFCS.2016.73.pdf), MFCS 2016, LIPIcs 58, §2, p. 73:4, paragraphs before Theorem 1 (the halting prerequisite: two zero-initialized counters, a single sink and arbitrary final contents).
