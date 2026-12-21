# EN-opacity and ET-EN-opacity are undecidable for discrete guarded METAs

Fix one of the three conditions (existential, weak or full) and one of the two observations (the final energy vector alone, or the duration paired with that vector). Given a discrete guarded multi-energy timed automaton with exactly two energy variables and one clock, it is undecidable whether the condition holds for that observation.

In other words, for each such choice $(\delta,O)$ no multi-stack Turing machine decides $Q_{\delta,O}$ on binary natural-number inputs, rejecting malformed codes and inputs of other dimensions. This is not a statement about observing time alone.

## Remarks

The source's claims beyond the statement above. For discrete automata the authors report decidability with a single energy variable or with only nonnegative updates (Table 1), and undecidability with two energies and one clock when observations instead sample the energy at unit intervals (Proposition 3).

## Depends on

- [Discrete guarded multi-energy timed automata](discrete-guarded-metas.md)
- [Runs and location reachability in discrete guarded METAs](runs-of-discrete-guarded-metas.md)
- [Time and energy observations for opacity](opacity-observations-of-discrete-guarded-metas.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Location reachability is undecidable for discrete guarded METAs](zero-time-location-reachability-undecidable.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Étienne André and Lydia Bakiri, *Opacity problems in multi-energy timed automata*, [extended author version of the SAC 2026 paper](https://arxiv.org/pdf/2512.04950v1) (arXiv:2512.04950v1, 2025), §5, Proposition 2, p. 6 and §E.1.4, p. 18 (the six problems); §§5.1–5.3, Theorems 1–4, pp. 6–8, §6.1, Proposition 3, p. 8 and Tables 1–2, p. 12 (remarks).
- Étienne André and Lydia Bakiri, *Opacity problems in multi-energy timed automata*, [Proceedings of the 41st ACM/SIGAPP Symposium on Applied Computing](https://doi.org/10.1145/3748522.3779881), SAC 2026, pp. 317–324 (not read; unverified).
