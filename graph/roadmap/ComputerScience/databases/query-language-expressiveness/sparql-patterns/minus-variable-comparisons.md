# Removing compatible matches with variable comparisons

Let $P,Q$ be SPARQL patterns and $G$ an RDF graph with at least two distinct terms
among its triples, counting all three positions. Use six pairwise distinct variables
$u,v,w,u',v',w'$ absent from $P,Q$, omitting their leading question marks. Write
$A$ for the union of $(u,v,w)$, $(w,u,v)$ and $(v,w,u)$, and $A'$ for the same pattern
on the primed variables. Set

$$
\begin{aligned}
B &=(Q\ \mathrm{AND}\ A\ \mathrm{AND}\ A')\ \mathrm{FILTER}\ u\ne u',\\
H &=\bigl((P\ \mathrm{OPT}\ B)\ \mathrm{AND}\ A\ \mathrm{AND}\ A'\bigr)
      \ \mathrm{FILTER}\ u=u'.
\end{aligned}
$$

Restrict every mapping of $[\![H]\!]_G$ to the variables occurring in $P$, retaining
only bindings present in that mapping. The resulting set is exactly the set of mappings
in $[\![P]\!]_G$ compatible with no member of $[\![Q]\!]_G$.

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

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, pp. 413–415, definitions of MINUS and SELECT and Lemma 15.
