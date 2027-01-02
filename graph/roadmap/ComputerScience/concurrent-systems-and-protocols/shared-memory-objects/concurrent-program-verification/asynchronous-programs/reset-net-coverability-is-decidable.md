# Coverability is decidable for reset nets

There is an algorithm that takes an initialized reset net with place set $S$ and a target $u\in\mathbb N^S$ and decides whether some marking $m$ reachable from the initial marking satisfies $m(p)\ge u(p)$ for every $p\in S$.

## Depends on

- [Petri nets with reset arcs](petri-nets-with-reset-arcs.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Dickson's lemma for finite products of well-quasi-orders](../../../petri-nets/decision-procedures/dickson-s-lemma.md)
- [Coverability is decidable for well-structured transition systems](../../../../../Logic/temporal-logic/model-checking-and-infinite-state-verification/timed-and-infinite-state-verification/coverability-is-decidable-for-well-structured.md)

## Sources

- Pierre Ganty and Rupak Majumdar, *Algorithmic Verification of Asynchronous Programs*, [arXiv:1011.0551v3](https://arxiv.org/abs/1011.0551v3) (2011), §7.3, Theorem 7.4 (coverability for the reset nets of Definition 7.3). Journal edition: [ACM TOPLAS 34(1), Article 6, 2012](https://doi.org/10.1145/2160910.2160915) (not read; unverified).
- Catherine Dufourd, Alain Finkel and Philippe Schnoebelen, [*Reset nets between decidability and undecidability*](https://www.lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/DFS-icalp98.pdf), ICALP 1998, LNCS 1443, pp. 103-115, §4, Theorems 3 and 4 (the backward algorithm and coverability for Reset Post G-nets).
