# The cyclic triple pattern for the RDF active domain

For an RDF graph $G$, $\operatorname{adom}(G)$ is the set of terms occurring in any of the three positions of its triples. For three distinct variables $?u,?v,?w$, the pattern denoted by $\mathrm{adom}$ in the difference constructions is

$$
(?u,?v,?w)\ \mathrm{UNION}\ (?w,?u,?v)\ \mathrm{UNION}\ (?v,?w,?u).
$$

## Depends on

- [Finite RDF graphs](finite-rdf-graphs.md)
- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.1, p. 414.
