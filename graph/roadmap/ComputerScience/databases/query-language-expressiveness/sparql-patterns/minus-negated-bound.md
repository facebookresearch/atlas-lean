# Removing compatible matches with a negated bound test

Let $P,Q$ be SPARQL patterns and $G$ any RDF graph. Choose three distinct variables
$u,v,w$ not occurring in either pattern, omitting their leading question marks. Put

$$
H=\bigl(P\ \mathrm{OPT}\ (Q\ \mathrm{AND}\ (u,v,w))\bigr)
   \ \mathrm{FILTER}\ \neg\mathrm{bound}(u).
$$

Then $[\![H]\!]_G$ consists exactly of the mappings in $[\![P]\!]_G$ compatible with
no mapping in $[\![Q]\!]_G$. This is the paper's MINUS operation; no projection is needed.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [Compatible tuples](../../relational-algebra/compatible.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, p. 413, definition of MINUS and Lemma 14 (attributed there to Arenas and Pérez).
