# Glimm-Lutz-Horrocks-Sattler: conjunctive query answering in SHIQ is decidable

Answering unions of conjunctive queries over SHIQ knowledge bases, with transitive roles allowed in the query as well as in the knowledge base, is decidable in time single exponential in the knowledge base and double exponential in the query, and in coNP in data complexity.

**Theorem (Glimm, Lutz, Horrocks and Sattler, 2008).** Consider the problem of deciding, given a $\mathcal{SHIQ}$ knowledge base $\mathcal{K}$ (role hierarchy, transitive roles, inverse roles, qualified number restrictions on simple roles with numbers encoded as in the paper, general TBox and ABox) and a Boolean union of conjunctive queries $q = q_1 \vee \dots \vee q_n$ whose atoms are concept atoms $C(x)$ over concept names and role atoms $r(x, y)$ over arbitrary roles of $\mathcal{K}$, transitive and non-simple ones included, whether $q$ holds in every model of $\mathcal{K}$. Then:

1. the problem is decidable by a deterministic algorithm running in time $2^{p(\lvert \mathcal{K} \rvert) \cdot 2^{p(\lvert q \rvert)}}$ for a polynomial $p$; in particular it is in $2\mathsf{EXPTIME}$ in combined complexity, and since conjunctive query entailment is already $2\mathsf{EXPTIME}$-hard for $\mathcal{ALCI}$, it is $2\mathsf{EXPTIME}$-complete (this concerns the combined complexity class, not optimality of the two-parameter bound);
2. for fixed TBox, role hierarchy and query, it is in $\mathsf{coNP}$ in the size of the ABox.

## Expansion

Each disjunct $q_i$ is first rewritten into a finite set of forest-shaped queries by collapsing variables, replacing transitive-role atoms by paths through fresh variables, and splitting off the parts mapped to ABox individuals; the rewritings are exponentially many in $\lvert q \rvert$. A model of $\mathcal K$ refutes $q$ iff it refutes every rewriting of every disjunct simultaneously, so it is not enough to test the disjuncts separately: for $\mathcal K$ with ABox assertion $(A \sqcup B)(a)$ and $q = A(a) \vee B(a)$, neither disjunct is entailed but the union is. The paper therefore forms *extended knowledge bases*: each adds to $\mathcal K$, at once for all rewritings of all disjuncts, the TBox axiom $\top \sqsubseteq \neg C_\rho$ for every tree-shaped rewriting $\rho$ (with $C_\rho$ the concept expressing a match of $\rho$) and, for every rewriting with a part mapped to individuals, one chosen negated ABox assertion falsifying that ground part. Then $\mathcal K \models q$ iff every extended knowledge base is inconsistent, and each is decided by a $\mathcal{SHIQ}$ consistency test in time exponential in its size, which yields the bound in item 1; for item 2 the choice of the negated assertions is guessed, giving $\mathsf{coNP}$.

Key unstated prerequisites needed before this node is ready for formalization:

- Forest-shaped canonical models of $\mathcal{SHIQ}$ knowledge bases.
- The query rewriting steps (collapsing, transitivity unfolding, splitting) and their completeness for forest-shaped models.
- Knowledge base consistency for $\mathcal{SHIQ}$ in exponential time.

## Depends on

- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)

## Proof depends on

- [ALC satisfiability with general TBoxes is EXPTIME-complete](../../../../Logic/modal-logic/description-logics/alc-with-general-tboxes/alc-general-tbox-satisfiability-exptime-complete.md)
- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [Lutz: conjunctive query entailment in ALCI is 2EXPTIME-complete](lutz-conjunctive-query-alci-2exptime.md)

## Sources

- B. Glimm, C. Lutz, I. Horrocks and U. Sattler, "Conjunctive query answering for the description logic SHIQ", Journal of Artificial Intelligence Research 31 (2008), pp. 157–204, [doi:10.1613/jair.2372](https://doi.org/10.1613/jair.2372) (decidability with the combined and data complexity bounds stated in the abstract and the main theorem).
