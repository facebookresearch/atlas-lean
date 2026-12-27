# Satisfiability of a SPARQL pattern

For a fixed set $F$ of filter classes, the input is a pattern $P$ in $\mathrm{SPARQL}(F)$.
It is satisfiable if there exists a finite RDF graph $G$ such that $[\![P]\!]_G$ contains
at least one solution mapping. The graph is not part of the input.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §2.1, p. 405, and §2.4 and the opening definition of §3, p. 407.
