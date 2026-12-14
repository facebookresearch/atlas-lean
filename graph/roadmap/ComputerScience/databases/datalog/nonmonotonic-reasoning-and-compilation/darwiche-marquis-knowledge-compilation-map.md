# Darwiche-Marquis: the knowledge compilation map

Darwiche and Marquis classified propositional compilation languages by succinctness and by the queries they support in polynomial time: decomposable negation normal form supports consistency and clausal entailment, and its deterministic version also supports validity and model counting.

**Theorem (Darwiche and Marquis, 2002).** A *negation normal form* (NNF) circuit is a rooted DAG whose leaves are literals or constants and whose internal nodes are $\wedge$ or $\vee$. It is *decomposable* (DNNF) if the children of every $\wedge$-node mention disjoint sets of variables, and *deterministic* if the children of every $\vee$-node are pairwise logically inconsistent; d-DNNF denotes decomposable and deterministic NNF. A circuit is *smooth* if all children of every $\vee$-node mention the same variables; every d-DNNF can be made smooth in polynomial time. For a circuit $\Delta$ and query arguments given as input, with running times polynomial in $\lvert \Delta \rvert$ plus the size of the clause, term or variable set:

1. for DNNF, consistency of $\Delta$, entailment of a clause by $\Delta$, conditioning on a consistent term (producing a DNNF), and forgetting a set of variables (producing a DNNF) are computable in polynomial time;
2. for d-DNNF, validity, entailment of a clause, implication of $\Delta$ by a term, and counting the models of $\Delta$ over a given variable set $V \supseteq \mathrm{vars}(\Delta)$ (the count over $\mathrm{vars}(\Delta)$ being multiplied by $2^{\lvert V \setminus \mathrm{vars}(\Delta) \rvert}$) are computable in polynomial time;
3. unless $\mathsf{P} = \mathsf{NP}$, there is no polynomial-time algorithm deciding validity of DNNF circuits, and none deciding consistency of NNF circuits.

## Expansion

Consistency of a DNNF is decided bottom-up: an $\wedge$-node is consistent if all children are, decomposability making their models combinable, and an $\vee$-node if some child is; clausal entailment $\Delta \models c$ reduces to inconsistency of $\Delta$ conditioned on $\neg c$, and forgetting replaces the literals of the forgotten variables by $\top$. On a smooth d-DNNF model counts multiply at $\wedge$-nodes, by decomposability, and add at $\vee$-nodes, by determinism and smoothness, which ensures that every child counts assignments over the same variables; validity is the special case of a full count. For item 3, every CNF is an NNF circuit, so consistency of NNF is $\mathsf{NP}$-hard; a DNF whose terms contain no complementary or repeated literals is a DNNF, and every DNF can be brought into this form in linear time by deleting contradictory terms and duplicate literals, so validity of DNNF is $\mathsf{coNP}$-hard.

Key unstated prerequisites needed before this node is ready for formalization:

- NNF circuits, decomposability, determinism and smoothness.
- Bottom-up evaluation of consistency and model counts over decomposable and deterministic circuits.
- $\mathsf{NP}$-completeness of CNF satisfiability and $\mathsf{coNP}$-completeness of DNF validity.

## Depends on

- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Relational product of ROBDDs](../../../../Logic/propositional-logic/binary-decision-diagrams/restriction-quantification-and-satisfying-paths/relational-product-of-robdds.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Sources

- A. Darwiche and P. Marquis, "A knowledge compilation map", Journal of Artificial Intelligence Research 17 (2002), pp. 229–264, [doi:10.1613/jair.989](https://doi.org/10.1613/jair.989) (Table 5 with Proposition 4.1 (polytime queries) and Table 7 with Proposition 5.1 (polytime transformations)).
