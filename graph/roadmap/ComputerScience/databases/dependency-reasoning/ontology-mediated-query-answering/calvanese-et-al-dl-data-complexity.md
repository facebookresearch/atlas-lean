# Calvanese et al.: data complexity of query answering in description logics

DL-Lite is essentially maximal for first-order rewritability: allowing qualified existential restrictions on the left of concept inclusions makes instance checking NLOGSPACE-hard, adding conjunction makes it PTIME-hard, and disjunction makes conjunctive query answering coNP-hard.

**Theorem (Calvanese, De Giacomo, Lembo, Lenzerini and Rosati, 2013).** Measure complexity in the size of the ABox, with the TBox and the query fixed (data complexity); all hardness results below hold under first-order reductions, the ABox produced being essentially the input itself. Let $A, A_1, A_2, B$ be concept names and $P$ a role name; "may contain inclusions $\exists P.A \sqsubseteq B$" means that arbitrary such inclusions are allowed, including recursive ones with $B = A$.

1. Instance checking is $\mathsf{NL}$-hard for the fixed TBox $\{\exists P.A \sqsubseteq A\}$.
2. Instance checking is $\mathsf{P}$-hard for a fixed TBox consisting of inclusions $\exists P_j.A \sqsubseteq B_j$ and $B_1 \sqcap B_2 \sqsubseteq A$.
3. Conjunctive query answering is $\mathsf{coNP}$-hard for the fixed TBox $\{L \sqsubseteq T \sqcup F\}$ and a fixed conjunctive query.

Hence none of these extensions of DL-Lite admits first-order rewriting of instance queries (items 1 and 2) or of conjunctive queries (item 3).

## Expansion

For item 1, a directed graph is encoded in the ABox by the role $P$ with $A(t)$ at the target; under $\exists P.A \sqsubseteq A$, the instance $A(s)$ is entailed iff $t$ is reachable from $s$, which needs the recursive inclusion. For item 2, path system accessibility, a $\mathsf{P}$-complete problem, is encoded with two roles for the two premises of each rule, the conjunction requiring both. For item 3, 2+2-SAT is reduced: each clause $c$ with positive literals $p_1, p_2$ and negative literals $n_1, n_2$ is an individual with roles $P_1, P_2, N_1, N_2$ to its variables, each variable satisfies $L$, and the constants for truth values satisfy $T$ and $F$; the fixed query asks for a clause whose positive variables are in $F$ and negative variables in $T$, which is entailed iff the formula is unsatisfiable. Non-rewritability is unconditional: a first-order rewritable problem is in $\mathsf{AC}^0$, first-order reductions compose with $\mathsf{AC}^0$ computations, and parity, which is in $\mathsf{L} \subseteq \mathsf{NL} \subseteq \mathsf{P}$ and in $\mathsf{coNP}$, is not in $\mathsf{AC}^0$, so none of the three problems can be first-order rewritable.

Key unstated prerequisites needed before this node is ready for formalization:

- Reachability, path system accessibility and a $\mathsf{coNP}$-complete satisfiability variant as source problems for the reductions.
- First-order definability versus $\mathsf{NL}$-hardness: the separation of $\mathsf{AC}^0$ from $\mathsf{NL}$-hard problems under $\mathsf{AC}^0$ reductions.
- Instance checking and conjunctive query answering over description logic knowledge bases.

## Depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [Calvanese-De Giacomo-Lembo-Lenzerini-Rosati: DL-Lite query answering is first-order rewritable](calvanese-et-al-dl-lite-rewritability.md)
- [The complexity class NL](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nl.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Sources

- D. Calvanese, G. De Giacomo, D. Lembo, M. Lenzerini and R. Rosati, "Data complexity of query answering in description logics", Artificial Intelligence 195 (2013), pp. 335–360, [doi:10.1016/j.artint.2012.10.003](https://doi.org/10.1016/j.artint.2012.10.003) (hardness results for extensions of DL-Lite in data complexity).
