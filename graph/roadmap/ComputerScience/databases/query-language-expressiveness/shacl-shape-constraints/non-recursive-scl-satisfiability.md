# Non-recursion and satisfiability in Shape Constraint Logic

A SHACL document is a set of shapes. A shape has a name, target declarations selecting nodes, and a constraint on those nodes. One shape directly references another if the latter's name occurs in the former's constraint. A document is **non-recursive** if no nonempty chain of such references returns to its starting shape. For a non-recursive document, a graph is valid if there is a [faithful assignment](faithful-shacl-assignments.md). A document is **satisfiable** if some graph is valid with respect to it; this is not the problem of validating a given graph.

For the translation between SHACL and [Shape Constraint Logic](scl-feature-fragments.md), an SCL sentence is well formed when every shape relation has exactly one defining constraint axiom. Its inverse translation is defined on these well-formed sentences. A sentence is called recursive when the document obtained by inverse translation is recursive. For constraints with no shape references there is no cycle to test.

**Sentence satisfiability** asks, given a sentence $\varphi$, whether some relational structure satisfies $\varphi$. For a constraint formula $\psi(x)$, **formula satisfiability** asks whether some structure has an element at which $\psi$ holds. These are unrestricted questions: a model is not required to be finite. In the SHACL interpretation the domain is the set of RDF terms, constants denote themselves, and filters have their prescribed interpretations.

## Depends on

- [Shape Constraint Logic: paths, constraints and sentences](scl-feature-fragments.md)
- [Faithful assignments and validity for non-recursive SHACL documents](faithful-shacl-assignments.md)

## Proof depends on

None; these are definitions.

## Sources

- P. Pareti, G. Konstantinidis and F. Mogavero, [*Satisfiability and containment of recursive SHACL*](https://doi.org/10.1016/j.websem.2022.100721), *Journal of Web Semantics* 74 (2022), 100721. [arXiv:2108.13063v2](https://arxiv.org/pdf/2108.13063v2), §§3.1–3.2 (shape references and non-recursion), §3.3 (document satisfiability), §§4.1–4.2 (well-formed sentences, inverse translation and models), and §7.2, proof of Theorem 16 (satisfiability at a point).
