# Expressing difference with a negated bound test

Let $P_1,P_2$ be patterns. Choose three distinct fresh variables $?u,?v,?w$ not used in either. On every RDF graph the following pattern has exactly the answers of $P_1\ \mathrm{MINUS}\ P_2$:

$$
\bigl(P_1\ \mathrm{OPT}\ (P_2\ \mathrm{AND}\ (?u,?v,?w))\bigr)\ \mathrm{FILTER}\ \neg\mathrm{bound}(?u).
$$

No projection or active-domain restriction is needed.

## Depends on

- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)
- [Difference by incompatibility of SPARQL solution mappings](incompatibility-difference-of-sparql-patterns.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4.1, Lemma 14, p. 413 (attributed to Arenas and Pérez).
