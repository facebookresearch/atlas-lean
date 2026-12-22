# Finite satisfiability of first-order queries over unary conjunctive views with inequalities is undecidable


Allowing inequalities in the bodies of unary conjunctive views makes finite satisfiability of first-order queries over those views undecidable, although it is decidable when the view bodies are plain conjunctive queries. For recursive unary conjunctive views, the source states undecidability of satisfiability over arbitrary structures (its Theorem 5.4).

**Theorem (Bailey, Dong and To).** The following problem is undecidable: given a relational vocabulary $\sigma$, a finite set $\mathcal{V}$ of unary conjunctive$^{\neq}$ views over $\sigma$ (conjunctive bodies with inequality atoms allowed) and a first-order sentence built from atoms $V(x)$, $V \in \mathcal{V}$, by $\neg$, $\wedge$ and $\exists$, is the sentence finitely satisfiable, that is, true in some finite $\sigma$-structure?

This is the finite-model argument in the proof sketch of Theorem 5.1 of the source, not the statement of Theorem 5.1, which reads "Satisfiability is undecidable" for satisfiability over all structures, finite or infinite (the two notions are distinguished in Section 2.1). The sketch, recalled below, checks local conditions on the successor relation, which force a chain from the first to the last element in a finite structure but not in an infinite one, so it establishes the finite version stated here and leaves a gap for infinite structures.

The vocabulary and the views are part of the input. For unary conjunctive$^{\mathrm{rec}}$ views, whose bodies are conjunctive queries without inequality but whose definitions may be recursive, Theorem 5.4 of the paper states undecidability of satisfiability over arbitrary structures, finite or infinite (with a proof sketch adapting the argument below). Theorem 5.2 recalls from earlier work that views with safe negation also give undecidability.

## Depends on

- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)
- [Datalog programs and the immediate consequence operator](../../datalog/datalog-programs-and-the-immediate-consequence-operator.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Unary-view successor checks force a chain from zero to last in finite structures](unary-view-finite-successor-chain.md)

## Expansion

The reduction starts with halting of a two-counter machine initialized with both counters zero. The database uses $\mathit{succ}$, unary endpoint markers $\mathit{zero}$ and $\mathit{last}$, one unary relation for each control state, and $\mathit{config}(t,s,c_1,c_2)$ for the computation. The linked successor-chain lemma accounts for functionality, injectivity, absence of loops, endpoint conditions, and the local predecessor and successor checks. These checks force a chain from zero to last in a finite model without ruling out disjoint cycles of length at least two.

The full reduction still requires the state-marker constraints, including disjointness from the endpoint markers; agreement between the elements occurring in $\mathit{succ}$ and the configuration timestamps; uniqueness of the configuration at each timestamp; the initial configuration check $\mathit{goodconfigzero}$; and the state and counter transition checks. It also requires the existential check $\mathit{halt}$ and the continuation check $\mathit{hasconfignext}$, which requires a successor carrying a configuration at each timestamp that has a configuration but no halting configuration. These tests must be expressed using only unary views, including elimination of the remaining nullary tests in the sketch.

Since last has no successor, agreement of the timestamp and successor domains together with $\mathit{hasconfignext}$ forces its configuration to be halting. The reduction must establish that the configurations on the chain from zero form a legal halting run and, conversely, that a halting run yields a finite structure satisfying all the checks. The global check $\mathit{halt}$ alone does not locate its witness on that chain: an unrelated cycle could contain a halting configuration while the chain from zero ends in a nonhalting configuration.

Over infinite structures, the local successor checks do not guarantee reachability of last: an infinite ray from zero can carry a nonhalting computation with a next configuration at each step, while last lies outside the successor relation. The role of inequality in expressing the local chain checks without recursion also remains to be justified. The sketch of Theorem 5.4 instead uses the recursive rules $\mathit{conn\_zero}(x)\leftarrow\mathit{zero}(x)$ and $\mathit{conn\_zero}(x)\leftarrow\mathit{conn\_zero}(y),\mathit{succ}(y,x)$ and the sentence $\exists x\,(\mathit{last}(x)\land\mathit{conn\_zero}(x))$. This alternative requires showing that the least fixed point is exactly finite-path reachability and that the reachability, configuration, and continuation checks together rule out the infinite-ray obstruction without the inequality tests.

## Sources

- James Bailey, Guozhu Dong and Anthony Widjaja To, "Logical Queries over Views: Decidability and Expressiveness", ACM Transactions on Computational Logic 11(2), pp. 1–35, 2010, <https://doi.org/10.1145/1656242.1656243>; the proof sketch of Theorem 5.1 (its finite-model argument is the main statement here), Theorem 5.4 (recursive views) and their proofs in Section 5 of arXiv:0803.2559v1 (the copy read), <https://arxiv.org/abs/0803.2559v1>.
