# Reducing designated-element satisfiability to constant equalities

Fix distinct IRIs $a,b$. Each Downward Algebra expression $e$ is translated to a $\mathrm{SPARQL}(=_c)$ pattern satisfiable exactly when $e$ is $ab$-satisfiable: it has a finite witness whose active domain contains both designated IRIs.

## Proof sketch

For relations with both designated elements in their active domain, the source uses the constant-equality construction for difference. To test the endpoints, choose six pairwise distinct variables $?u,?v,?w,?u',?v',?w'$ that do not occur in $P_e$. Join $(?u,?v,?w)\ \mathrm{UNION}\ (?w,?v,?u)$ to its primed copy and filter by $?u=a$ and $?u'=b$. Join the resulting test to $P_e$.

## Depends on

- [Downward Algebra satisfiability with two designated elements](designated-elements-satisfiability-in-the-downward-algebra.md)
- [Satisfiability of a SPARQL pattern](satisfiability-of-a-sparql-pattern.md)
- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)

## Proof depends on

- [Encoding Downward Algebra expressions by SPARQL patterns](encoding-downward-algebra-in-sparql.md)
- [Expressing difference with constant equalities](minus-by-constant-equalities.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.4, p. 417.
