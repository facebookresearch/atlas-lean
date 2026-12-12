# Set semantics of SPARQL patterns

Zhang, Van den Bussche and Picalausa follow the core SPARQL formalization of Arenas, Gutierrez and Pérez. In their set semantics, a solution mapping $\mu$ is a function from a finite set of variables to the RDF terms $U$, extended to constants by $\mu(c)=c$. Two mappings are compatible if they agree on the intersection of their domains. The evaluation $[\![P]\!]_G$ of a pattern on an RDF graph $G$ is the following **set** of mappings:

- A triple pattern $(u,v,w)$ returns the mappings defined on exactly its variables for which $(\mu(u),\mu(v),\mu(w))\in G$. In particular a literal in subject position yields no mapping.
- UNION takes the union of the two answer sets. AND returns $\mu_1\cup\mu_2$ for each compatible pair of answers, one from each operand.
- OPT returns those same unions and also every left answer compatible with no right answer.
- FILTER keeps the answers satisfying its condition. A bound test asks whether the variable is in the domain and a negated bound test asks whether it is absent. A comparison requires every variable it mentions to be bound and then tests equality or nonequality of the indicated values. An unbound variable satisfies neither comparison.

## Depends on

- [Finite RDF graphs](finite-rdf-graphs.md)
- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §2, p. 405 (credit to Arenas, Gutierrez and Pérez); §2.3 and the opening of §3, pp. 406–407 (evaluation and literal subjects).
