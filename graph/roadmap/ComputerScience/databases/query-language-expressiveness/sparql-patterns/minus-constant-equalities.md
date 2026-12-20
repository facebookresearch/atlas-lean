# Removing compatible matches with constant equalities

Fix distinct constants $a,b$ and let $G$ be an RDF graph in whose triples both occur,
counting all three positions. For arbitrary SPARQL patterns $P,Q$, choose three distinct
variables $u,v,w$ absent from both patterns, omitting their leading question marks. Write
$A$ for the union of $(u,v,w)$, $(w,u,v)$ and $(v,w,u)$. Set

$$
\begin{aligned}
B &=(Q\ \mathrm{AND}\ A)\ \mathrm{FILTER}\ u=a,\\
H &=\bigl((P\ \mathrm{OPT}\ B)\ \mathrm{AND}\ A\bigr)\ \mathrm{FILTER}\ u=b.
\end{aligned}
$$

Restrict each mapping of $[\![H]\!]_G$ to its domain intersected with the variables of
$P$. These restrictions form exactly the set of mappings in $[\![P]\!]_G$ compatible
with no member of $[\![Q]\!]_G$.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [Active domain of a set of tuples](../../relational-algebra/adom.md)
- [Restriction of a tuple](../../relational-algebra/restrict.md)
- [Compatible tuples](../../relational-algebra/compatible.md)

## Proof depends on

- [An active-domain pattern for RDF graphs](active-domain-pattern.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, pp. 413–415, definitions of MINUS, SELECT and the active-domain pattern, and Lemma 16.
