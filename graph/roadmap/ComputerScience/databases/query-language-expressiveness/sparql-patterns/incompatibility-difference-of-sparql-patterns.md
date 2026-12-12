# Difference by incompatibility of SPARQL solution mappings

For patterns $P_1,P_2$ and an RDF graph $G$, the paper writes $P_1\ \mathrm{MINUS}\ P_2$ for the operation with answer set

$$
\{\mu_1\in[\![P_1]\!]_G:\text{no }\mu_2\in[\![P_2]\!]_G\text{ is compatible with }\mu_1\}.
$$

Compatibility here means agreement on all shared variables. This is the difference on sets of mappings used in the definition of OPT.

## Depends on

- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §2.3, p. 406, and §4.1, p. 413.
