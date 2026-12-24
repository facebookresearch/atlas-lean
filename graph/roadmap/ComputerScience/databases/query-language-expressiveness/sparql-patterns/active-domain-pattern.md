# An active-domain pattern for RDF graphs

For an RDF graph $G$, let $\operatorname{adom}(G)$ contain exactly the terms appearing in
any position of its triples, **including predicates**. For three distinct variables $u,v,w$
(written without question marks), put

$$
A(u,v,w)=(u,v,w)\ \mathrm{UNION}\ (w,u,v)\ \mathrm{UNION}\ (v,w,u).
$$

For every $G$ and each $t\in\{u,v,w\}$,

$$
\{\mu(t)\mid \mu\in[\![A(u,v,w)]\!]_G\}=\operatorname{adom}(G).
$$

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [Active domain of a set of tuples](../../relational-algebra/adom.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, p. 414, active-domain construction preceding Lemma 15.
