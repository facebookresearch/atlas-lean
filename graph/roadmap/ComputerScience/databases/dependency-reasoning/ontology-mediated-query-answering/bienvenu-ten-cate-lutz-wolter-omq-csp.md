# Bienvenu-ten Cate-Lutz-Wolter: ontology-mediated queries are equivalent to CSPs

Ontology-mediated queries pairing an ALC ontology with an atomic or Boolean atomic query have exactly the expressive power of complements of (generalized) constraint satisfaction problems, and with unions of conjunctive queries that of coMMSNP; hence their PTIME/coNP dichotomy is equivalent to the Feder-Vardi dichotomy.

**Theorem (Bienvenu, ten Cate, Lutz and Wolter, 2014).** An *ontology-mediated query* $(\mathcal{O}, q)$ consists of an $\mathcal{ALC}$ TBox $\mathcal{O}$ and a query $q$ over a data schema $\mathbf S$ of concept and role names (unary and binary relations); on an $\mathbf S$-ABox $\mathcal A$ it returns the certain answers of $q$ over $(\mathcal{O}, \mathcal{A})$, every candidate tuple being an answer when $(\mathcal O, \mathcal A)$ is inconsistent. The query languages are atomic queries $A(x)$ (AQ), Boolean atomic queries $\exists x\, A(x)$ (BAQ) and unions of conjunctive queries (UCQ). For a finite $\mathbf S$-structure $B$, $\mathrm{coCSP}(B)$ is the class of finite $\mathbf S$-structures with no homomorphism to $B$; a *generalized* coCSP is given by a finite set of templates and contains the structures that map to none of them; for unary queries, templates are *pointed* $(B, b)$ and homomorphisms map the answer candidate to $b$.

1. For every OMQ in $(\mathcal{ALC}, \mathrm{BAQ})$ there is a single template $B$ such that the ABoxes entailing the query are exactly $\mathrm{coCSP}(B)$, and conversely every $\mathrm{coCSP}(B)$ over a schema of unary and binary relations is defined by such an OMQ; for $(\mathcal{ALC}, \mathrm{AQ})$ the same holds with a generalized coCSP over pointed templates.
2. $(\mathcal{ALC}, \mathrm{UCQ})$ has the same expressive power as the complement of monotone monadic SNP (coMMSNP).
3. Consequently each OMQ in these classes is in $\mathsf{P}$ or $\mathsf{coNP}$-complete in data complexity if and only if the CSP dichotomy holds; the paper proved this equivalence with the then-open Feder–Vardi conjecture, which is now a theorem (Bulatov; Zhuk), so the dichotomy holds.
4. (Theorem 17) Deciding whether an OMQ in $(\mathcal{ALC}, \mathrm{AQ})$, or in $(\mathcal{ALC}, \mathrm{BAQ})$, is first-order rewritable is $\mathsf{NEXPTIME}$-complete, and so is deciding Datalog-rewritability.

## Expansion

For item 1, the template is built from the types (sets of subconcepts of $\mathcal O$ realizable in models of $\mathcal O$) avoiding the query concept: an ABox fails to entail the query exactly when it can be labelled consistently with such types, that is, when it maps homomorphically to the template whose elements are the types and whose role edges are the compatible pairs; inconsistent ABoxes map to no template and entail everything. Conversely a template $B$ is simulated by a TBox that guesses, for each individual, an element of $B$ by a disjunction of fresh concepts and forbids non-homomorphic edges, with a Boolean atomic query detecting a violation. Item 2 extends this correspondence to queries with conjunctions through the monadic second-order quantification of MMSNP, the translation from coMMSNP to OMQs being polynomial and the converse exponential. Item 3 transfers the CSP dichotomy through these correspondences and through the reduction of MMSNP to CSP (Feder and Vardi; derandomized by Kun). The $\mathsf{NEXPTIME}$ bounds of item 4 are proved in the paper through the characterization of rewritability for CSPs with templates of exponential size and a matching encoding; they are not obtained by lifting the $\mathsf{NP}$-completeness of CSPs.

Key unstated prerequisites needed before this node is ready for formalization:

- Monadic disjunctive Datalog and its fragments corresponding to ontology-mediated queries.
- Type-based templates for $\mathcal{ALC}$ and $\mathcal{ALCU}$ ontologies and the homomorphism characterization of certain answers.
- Generalized CSPs with constant symbols, the logic MMSNP, and FO- and Datalog-definability of coCSPs.

## Depends on

- [The Feder–Vardi Dichotomy Conjecture and its algebraic form](../../../../TheoryOfComputation/np-completeness/satisfiability/finite-domain-csp-dichotomy/feder-vardi-dichotomy-conjecture.md)
- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NEXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)

## Proof depends on

- [The Feder–Vardi Dichotomy Conjecture and its algebraic form](../../../../TheoryOfComputation/np-completeness/satisfiability/finite-domain-csp-dichotomy/feder-vardi-dichotomy-conjecture.md)
- [Conjunctive queries and certain answers over knowledge bases](../../../../Logic/modal-logic/description-logics/query-inseparability-for-alc-ontologies/conjunctive-queries-and-certain-answers.md)
- [The class coNP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/co-np.md)
- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NEXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/nexp.md)

## Sources

- M. Bienvenu, B. ten Cate, C. Lutz and F. Wolter, "Ontology-based data access: a study through disjunctive Datalog, CSP, and MMSNP", ACM Transactions on Database Systems 39(4) (2014), Article 33, [doi:10.1145/2661643](https://doi.org/10.1145/2661643) (the equivalences with fragments of disjunctive Datalog, (generalized) coCSPs and coMMSNP, the dichotomy theorems and the rewritability results).
- M. Bienvenu, B. ten Cate, C. Lutz and F. Wolter, "Ontology-based data access: a study through disjunctive Datalog, CSP, and MMSNP", arXiv version of the conference paper, [https://arxiv.org/abs/1301.6479](https://arxiv.org/abs/1301.6479) (Theorems 3, 5, 8, 12, 13 and 17).
