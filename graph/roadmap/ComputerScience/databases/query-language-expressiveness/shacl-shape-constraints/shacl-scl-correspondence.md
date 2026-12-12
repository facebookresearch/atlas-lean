# Faithful SHACL assignments and models of the SCL translation

Let $G$ be a graph, $M$ a SHACL document in the paper's standardised syntax, and $\sigma$ a total shape assignment for $G,M$. In the induced structure $I$, the graph relations contain the facts $R(a,b)$ for triples $(a,R,b)$, and the shape relations contain $s(a)$ for positive assignments $s\in\sigma(a)$. For the document-to-sentence translation $\tau$, the assignment is faithful for $G,M$ if and only if $I\models\tau(M)$.

Conversely, given a structure $I$ in the SHACL interpretation and a well-formed SCL sentence $\varphi$, let $G$ consist of its graph facts as triples, and $\sigma$ assign each shape positively or negatively according to its unary predicate. Then $I\models\varphi$ if and only if $\sigma$ is faithful for $G$ and the document $\tau^{-}(\varphi)$ given by the inverse translation. The well-formedness restriction is the domain of that inverse translation.

## Depends on

- [Faithful assignments for SHACL shapes](faithful-shacl-assignments.md)
- [Well-formed SCL sentences and their SHACL interpretation](non-recursive-scl-satisfiability.md)
- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)

## Proof depends on

The component-by-component correspondence of the forward and inverse translations is a proof obligation.

## Expansion

Record the translation of standardised documents in Appendix A and the inverse translation of well-formed sentences in Appendix B, including the target axioms in Table 3. The source indicates structural induction on the syntax; it does not supply a separate proof for each component in the theorem statement.

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2#page=17), §4.1, Definitions 11–13 and Theorem 3, §4.2 (canonical interpretation), and Appendices A–B (standardised documents and the forward and inverse translations).
