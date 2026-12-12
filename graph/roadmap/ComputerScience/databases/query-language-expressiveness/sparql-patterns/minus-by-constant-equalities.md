# Expressing difference with constant equalities

Fix distinct constants $a,b$. Let $P_1,P_2$ be patterns and let $G$ be an RDF graph whose active domain contains both $a$ and $b$. The answers to $P_1\ \mathrm{MINUS}\ P_2$ are obtained by projecting the following construction onto the variables of $P_1$. Use an active-domain pattern on three fresh variables, with distinguished variable $?u$. Join $P_2$ to this pattern and filter by $?u=a$; use the result as the right operand of an OPT with left operand $P_1$. Join the result again to the same active-domain pattern and filter by $?u=b$. The only added filters are constant equalities.

## Proof sketch

The source uses the argument for variable comparisons with a different incompatible pair of conditions: a right match binds the distinguished variable to $a$, while the outer filter requires $b$.

## Depends on

- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)
- [Difference by incompatibility of SPARQL solution mappings](incompatibility-difference-of-sparql-patterns.md)
- [Projection of SPARQL solutions](projection-of-sparql-solutions.md)
- [The cyclic triple pattern for the RDF active domain](rdf-active-domain-and-cyclic-triple-pattern.md)

## Proof depends on

- [A SPARQL pattern for the active domain of an RDF graph](active-domain-pattern.md)
- [Expressing difference with variable comparisons](minus-by-variable-comparisons.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.1, Lemma 16 and its proof, p. 415.
