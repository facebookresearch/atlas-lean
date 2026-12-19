# Expressing difference with variable comparisons

Let $P_1,P_2$ be patterns and let the active domain of $G$ have at least two distinct elements. Let $A,A'$ be the active-domain pattern on two disjoint triples of fresh variables, with distinguished variables $?u,?u'$ respectively. None occurs in $P_1$ or $P_2$. Put

$$
Q=((P_2\ \mathrm{AND}\ A\ \mathrm{AND}\ A')\ \mathrm{FILTER}\ {?u\ne ?u'}),
$$

$$
P=(((P_1\ \mathrm{OPT}\ Q)\ \mathrm{AND}\ A\ \mathrm{AND}\ A')\ \mathrm{FILTER}\ {?u=?u'}).
$$

On $G$, projecting $P$ onto the variables occurring in $P_1$ gives exactly the answers of $P_1\ \mathrm{MINUS}\ P_2$.

## Proof sketch

Any successful right match binds the two distinguished variables to unequal terms and cannot survive the final equality. On the other hand, two distinct active-domain values are available for extending a right match, while an unmatched left mapping can be extended with equal distinguished values. Projection removes the auxiliary bindings.

## Depends on

- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)
- [Difference by incompatibility of SPARQL solution mappings](incompatibility-difference-of-sparql-patterns.md)
- [Projection of SPARQL solutions](projection-of-sparql-solutions.md)
- [The cyclic triple pattern for the RDF active domain](rdf-active-domain-and-cyclic-triple-pattern.md)

## Proof depends on

- [A SPARQL pattern for the active domain of an RDF graph](active-domain-pattern.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.1, Lemma 15, pp. 414–415.
