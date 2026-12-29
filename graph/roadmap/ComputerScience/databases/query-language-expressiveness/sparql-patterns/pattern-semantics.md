# Set semantics of SPARQL patterns

On an RDF graph $G$, a pattern $P$ returns a set $[\![P]\!]_G$ of solution mappings.
A mapping $\mu$ assigns RDF terms to a finite subset $\operatorname{dom}(\mu)$ of the
variable set $V$. When evaluating a term, put $\mu(c)=c$ for every
constant $c$; this does not add variables to the domain.

Two mappings are compatible if they agree wherever both are defined. Write $M\bowtie N$
for the set of merges $\mu\cup\nu$ with $\mu\in M$, $\nu\in N$ compatible. Write $D(M,N)$
for the mappings in $M$ compatible with **no** member of $N$.

- For a triple pattern $(u,v,w)$ take precisely the mappings with domain
  $\{u,v,w\}\cap V$ for which $(\mu(u),\mu(v),\mu(w))\in G$.
- For subpatterns with answers $M,N$, UNION gives $M\cup N$, AND gives $M\bowtie N$,
  and OPT gives $(M\bowtie N)\cup D(M,N)$, with $M$ the left answer.
- FILTER keeps exactly the mappings satisfying its test. The positive bound test asks
  for membership in the domain, the negated one for nonmembership. An equality or
  nonequality, whether against a variable or a constant, requires **all** variables in
  the comparison to be bound and the indicated comparison of values to hold.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Tuple](../../relational-algebra/tuple.md)
- [Tuple over a schema](../../relational-algebra/is-over.md)
- [Compatible tuples](../../relational-algebra/compatible.md)
- [Merge of two tuples](../../relational-algebra/merge.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §2.3, pp. 406–407.
