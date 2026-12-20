# Satisfiability of non-recursive SHACL reduces to SCL satisfiability

Given a non-recursive SHACL document $M$, deciding whether some graph is valid with respect to $M$ reduces to sentence satisfiability in Shape Constraint Logic. Pareti, Konstantinidis and Mogavero translate the document to a sentence $\tau(M)$ and existentially quantify its unary shape predicates. Satisfiability of this existential closure is the same as satisfiability of the SCL sentence with the shape predicates left to be interpreted. The SHACL interpretation uses canonical models: RDF terms are the domain, constants denote themselves, and filters and datatype orders have their specified interpretations. The decision problem here is unrestricted satisfiability, not satisfiability on finite graphs.

In the reverse translation, take only well-formed SCL sentences in the syntax covered by Appendix B. In particular, its property-pair order clauses translate $<$ and $\leq$ to `sh:lessThan` and `sh:lessThanOrEquals` (**O′**); they do not give reverse translations for the additional $>$ and $\geq$ comparisons of full **O**.

## Depends on

- [Non-recursion, document satisfiability and well-formed SCL sentences](non-recursive-scl-satisfiability.md)
- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)

## Proof depends on

- [Faithful assignments for SHACL shapes](faithful-shacl-assignments.md)

## Expansion

Record the document translation and the satisfiability step that existentially quantifies the shape predicates (§§4.2–5.1). For the inverse syntax, use only the component clauses given in Appendix B.

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=20), §4.2, p. 20 (canonical models and Proposition 1); §5.1, Corollary 3 and the conclusion on pp. 21–22 (document satisfiability and the reduction for non-recursive documents); §4.1 and Appendix B, p. 49 (well-formedness and the two property-pair order clauses).
