# The unary views encoding a counter-machine run

The reduction of halting to satisfiability over unary conjunctive views with inequalities stores a run of a two-counter machine in a database and checks its local conditions through unary views.

Let $M$ be a two-counter machine. The vocabulary $\sigma_M$ has a binary relation $\mathit{succ}$, unary relations $\mathit{zero}$ and $\mathit{last}$, one unary relation per control state of $M$, and a relation $\mathit{config}$ of arity four, read as: $\mathit{config}(t, s, c_1, c_2)$ records that at time $t$ the machine is in state $s$ with counter values $c_1$ and $c_2$.

The views are unary conjunctive views with inequalities in their bodies, in the sense of [conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md), and the query is a first-order sentence over the atoms $V(x)$, as in [first-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md). Together they express:

1. $\mathit{succ}$ is functional, injective and loop-free;
2. no element of $\mathit{zero}$ has a predecessor, and no element of $\mathit{last}$ has a successor;
3. every element occurring in $\mathit{succ}$ lies in $\mathit{zero}$ or has a predecessor, and every element with a predecessor has a successor or lies in $\mathit{last}$;
4. $\mathit{zero}$ is nonempty, and every element of $\mathit{zero}$ carries a configuration, which is the initial one of $M$, with both counters zero (the sentence $\mathit{goodconfigzero}$ over the views);
5. the configurations at an element and at its successor follow the transition function of $M$;
6. some element carries a halting configuration (the view $\mathit{halt}$);
7. every element whose configuration is not halting has a successor carrying a configuration (the sentence $\mathit{hasconfignext}$ over the views);
8. each control-state relation has exactly one element, and these elements are pairwise different; the element of the relation of a state $q$ denotes $q$;
9. $\mathit{config}$ has at most one tuple with a given first component, so that an element carries at most one configuration.

Inequality atoms in the view bodies are used for the functionality and injectivity of $\mathit{succ}$ in condition 1 and for conditions 8 and 9.

## Depends on

- [First-order queries over unary conjunctive views](first-order-unary-conjunctive-view-queries.md)
- [Conjunctive queries with inequalities](../conjunctive-queries/conjunctive-queries-with-inequalities.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): the machines encoded here
- [One step of a counter machine](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-step.md): use two registers and a single halt label for all positions beyond the program.

## Expansion

Compare the local conditions with §5, Theorem 5.1, particularly the halt convention. Use the [successor and uniqueness tests](unary-tests-for-successors-and-unique-configurations.md), the [step tests](unary-step-tests-for-two-counters.md) and the [construction of the sentence](constructing-the-counter-machine-view-sentence.md). A counter value $k$ on a run is represented by the element reached in $k$ successor steps from a zero element. This interpretation along the run does not require a reachability test in a view.

## Sources

- James Bailey, Guozhu Dong and Anthony Widjaja To, "Logical Queries over Views: Decidability and Expressiveness", ACM Transactions on Computational Logic 11(2), pp. 1–35, 2010, <https://doi.org/10.1145/1656242.1656243>; proof of Theorem 5.1 in Section 5 of arXiv:0803.2559v1, <https://arxiv.org/abs/0803.2559v1> (not read; unverified).
