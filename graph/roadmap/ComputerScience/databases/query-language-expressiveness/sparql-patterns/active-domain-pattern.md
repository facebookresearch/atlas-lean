# A SPARQL pattern for the active domain of an RDF graph

Let $A$ be the cyclic active-domain pattern on distinct variables $?u,?v,?w$. For every RDF graph $G$ and each $t\in\{?u,?v,?w\}$,

$$
\operatorname{adom}(G)=\{\mu(t):\mu\in[\![A]\!]_G\}.
$$

In particular all three variables range over the full active domain, predicates included.

## Depends on

- [The cyclic triple pattern for the RDF active domain](rdf-active-domain-and-cyclic-triple-pattern.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.1, p. 414.
