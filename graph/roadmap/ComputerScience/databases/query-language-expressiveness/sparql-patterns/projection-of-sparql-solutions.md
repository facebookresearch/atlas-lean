# Projection of SPARQL solutions

Let $P$ be a pattern and $S$ a finite set of variables. On an RDF graph $G$, the answers to $\mathrm{SELECT}_S\ P$ are the restrictions $\mu|_{S\cap\mathrm{dom}(\mu)}$ of the mappings $\mu\in[\![P]\!]_G$. The result is a set of mappings: it adds no binding for a variable of $S$ absent from the original domain.

## Depends on

- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.1, p. 414.
