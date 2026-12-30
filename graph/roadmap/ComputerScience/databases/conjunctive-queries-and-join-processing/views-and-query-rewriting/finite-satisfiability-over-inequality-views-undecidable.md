# Finite satisfiability of first-order queries over unary conjunctive views with inequalities is undecidable


Allowing inequalities in the bodies of unary conjunctive views makes finite satisfiability of first-order queries over those views undecidable, although it is decidable when the view bodies are plain conjunctive queries.

**Theorem (Bailey, Dong and To).** The following problem is undecidable: given a relational vocabulary $\sigma$, a finite set $\mathcal{V}$ of unary conjunctive$^{\neq}$ views over $\sigma$ (conjunctive bodies with inequality atoms allowed) and a first-order sentence built from atoms $V(x)$, $V \in \mathcal{V}$, by $\neg$, $\wedge$ and $\exists$, is the sentence finitely satisfiable, that is, true in some finite $\sigma$-structure?

This is the finite-model argument in the proof sketch of Theorem 5.1 of the source, not the statement of Theorem 5.1, which reads "Satisfiability is undecidable" for satisfiability over all structures, finite or infinite (the two notions are distinguished in Section 2.1) (not read; unverified). The sketch, whose steps are the pages listed below, checks local conditions on the successor relation, which force a chain from the first to the last element in a finite structure but not in an infinite one, so it establishes the finite version stated here and leaves a gap for infinite structures.

The vocabulary and the views are part of the input.

## Depends on

- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): halting on both counters zero is undecidable
- [The unary views encoding a counter-machine run](counter-machine-conditions-in-unary-views.md): the views and the sentence, computable from the machine
- [Finite models of the counter-machine conditions carry a halting run](finite-models-of-the-counter-machine-conditions.md): the sentence is finitely satisfiable exactly when the machine halts, so a decision procedure here would decide halting

## Remarks

The source's claims beyond the statement above. For unary conjunctive views whose bodies are conjunctive queries without inequality but whose definitions may be [recursive](../../datalog/datalog-programs-and-the-immediate-consequence-operator.md), satisfiability over arbitrary structures, finite or infinite, is undecidable (Bailey, Dong and To, Theorem 5.4, with a proof sketch that adapts the same argument, using that $\mathit{zero}$ is connected to $\mathit{last}$) (not read; unverified). Views with safe negation also give undecidability (their Theorem 5.2, recalled there from earlier work) (not read; unverified).

## Expansion

A good expansion starts by comparing the statement on finite models with Theorem 5.1 and its proof sketch in Section 5 of the paper cited below. Once the two linked pages on the encoding are complete, what is left is:

- a page that says that the vocabulary, the views and the sentence are computable from the machine;
- the deduction from the undecidability of halting on both counters zero, through the equivalence of halting with finite satisfiability of the sentence.

## Sources

- James Bailey, Guozhu Dong and Anthony Widjaja To, "Logical Queries over Views: Decidability and Expressiveness", ACM Transactions on Computational Logic 11(2), pp. 1–35, 2010, <https://doi.org/10.1145/1656242.1656243>; the proof sketch of Theorem 5.1 (its finite-model argument is the main statement here), Theorem 5.4 (recursive views) and their proofs in Section 5 of arXiv:0803.2559v1, <https://arxiv.org/abs/0803.2559v1> (not read; unverified).
