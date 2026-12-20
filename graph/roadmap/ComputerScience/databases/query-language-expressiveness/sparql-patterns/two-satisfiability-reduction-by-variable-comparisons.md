# Reducing two-satisfiability to SPARQL variable comparisons

Each Downward Algebra expression $e$ is translated to a $\mathrm{SPARQL}(=,\ne)$ pattern satisfiable exactly when $e$ is two-satisfiable: there must exist a finite witness relation with at least two distinct elements in its active domain.

## Proof sketch

The source adapts the encoding by requiring its equality of endpoint pairs only for relations on at least two elements, and uses the variable-comparison construction for difference. It joins the resulting $P_e$ to a test on two triple patterns $(?u,?v,?w)$ and $(?u',?v',?w')$ with fresh variables. The test takes the union of three copies of their join, filtered respectively by $?u\ne ?u'$, $?w\ne ?w'$ and $?u\ne ?w'$. Thus it tests the endpoints of the represented relation, not the predicates of the graph.

## Depends on

- [Two-satisfiability in the Downward Algebra](two-satisfiability-in-the-downward-algebra.md)
- [Satisfiability of a SPARQL pattern](satisfiability-of-a-sparql-pattern.md)
- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)

## Proof depends on

- [Encoding Downward Algebra expressions by SPARQL patterns](encoding-downward-algebra-in-sparql.md)
- [Expressing difference with variable comparisons](minus-by-variable-comparisons.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.3, p. 416.
