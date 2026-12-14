# Kikot-Kontchakov-Podolskii-Zakharyaschev: exponential lower bounds for OMQ rewritings

Although OWL 2 QL ontology-mediated queries are first-order rewritable, their positive existential and nonrecursive Datalog rewritings can require exponential size, and polynomial first-order rewritings exist for all of them only if NP is contained in P/poly.

**Theorem (Kikot, Kontchakov, Podolskii and Zakharyaschev, 2012).** For an OWL 2 QL ($\text{DL-Lite}_{\mathcal{R}}$) TBox $\mathcal{T}$ and a Boolean conjunctive query $q$, a *rewriting* of $(\mathcal{T}, q)$ is a query $q'$ over the concept and role names, evaluated on an ABox $\mathcal A$ viewed as a finite structure whose domain is the set of individuals of $\mathcal A$, using equality but no constants, no order and no other built-in relations, such that for every ABox $\mathcal{A}$ consistent with $\mathcal{T}$, $(\mathcal{T}, \mathcal{A}) \models q$ iff $\mathcal A \models q'$. Rewriting languages: PE (positive existential first-order formulas), NDL (nonrecursive Datalog programs) and FO (first-order formulas).

1. There are a constant $c > 0$ and a sequence of ontology-mediated queries $(\mathcal{T}_n, q_n)$ of size polynomial in $n$ such that every PE rewriting and every NDL rewriting of $(\mathcal{T}_n, q_n)$ has size at least $2^{n^c}$.
2. If every OWL 2 QL ontology-mediated query has an FO rewriting of size polynomial in the size of the query, then $\mathsf{NP} \subseteq \mathsf{P}/\mathsf{poly}$.

These bounds depend on the rewriting conventions: if rewritings may use additional constants or built-in relations on the data, polynomial nonrecursive Datalog rewritings become possible (Gottlob and Schwentick). Moreover (Bienvenu, Kikot, Kontchakov, Podolskii and Zakharyaschev, 2018), for every fixed $\ell$, ontology-mediated queries with an arbitrary OWL 2 QL TBox and a tree-shaped conjunctive query with at most $\ell$ leaves have NDL rewritings of size polynomial in the size of the query.

## Expansion

The lower bounds use ABoxes with a single individual $a$: on such an ABox, a rewriting is evaluated on a one-element structure, where every quantifier ranges over $a$, so a PE rewriting becomes a monotone Boolean formula, an NDL rewriting a monotone Boolean circuit, and an FO rewriting a Boolean formula, each of size linear in the rewriting, in the variables recording which assertions $A(a)$ and $P(a, a)$ hold. The TBoxes $\mathcal T_n$ generate tree-shaped anonymous parts in which $q_n$ can be matched in ways that encode a hypergraph function, chosen so that it computes a hard monotone function such as the existence of a $k$-clique in a graph encoded by the assertions. Exponential lower bounds on the size of monotone formulas and monotone circuits for clique then give item 1, and, since the encoded function is $\mathsf{NP}$-complete for suitable parameters, polynomial-size Boolean formulas for it would give polynomial-size circuits for an $\mathsf{NP}$-complete problem, which is item 2. The bounded-leaf upper bound constructs an NDL rewriting from a polynomial-size representation of the possible tree-shaped matches.

Key unstated prerequisites needed before this node is ready for formalization:

- Rewriting languages PE, NDL and FO over ABoxes as plain finite structures, without constants or order.
- Translation of rewritings on single-individual ABoxes into monotone formulas, monotone circuits and Boolean formulas of linear size.
- Monotone formula and circuit lower bounds for clique, and the meaning of $\mathsf{NP} \subseteq \mathsf{P}/\mathsf{poly}$.

## Depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial time with polynomial advice](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Proof depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [Calvanese-De Giacomo-Lembo-Lenzerini-Rosati: DL-Lite query answering is first-order rewritable](calvanese-et-al-dl-lite-rewritability.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial time with polynomial advice](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/ppoly.md)

## Sources

- S. Kikot, R. Kontchakov, V. Podolskii and M. Zakharyaschev, "Exponential lower bounds and separation for query rewriting", Automata, Languages, and Programming (ICALP 2012), Lecture Notes in Computer Science 7392, Springer, 2012, pp. 263–274, [doi:10.1007/978-3-642-31585-5_26](https://doi.org/10.1007/978-3-642-31585-5_26) (main lower-bound theorems).
- M. Bienvenu, S. Kikot, R. Kontchakov, V. Podolskii and M. Zakharyaschev, "Ontology-mediated queries: combined complexity and succinctness of rewritings via circuit complexity", Journal of the ACM 65(5) (2018), Article 28, [doi:10.1145/3191832](https://doi.org/10.1145/3191832) (polynomial nonrecursive Datalog rewritings for tree-shaped queries with boundedly many leaves).
