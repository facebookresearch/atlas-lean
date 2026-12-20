# Active-domain restrictions on Downward Algebra satisfiability

The active domain $\operatorname{adom}(J)$ of a finite binary relation $J$ consists of
all values occurring in either coordinate of its pairs. The following variants of finite
satisfiability restrict the witness $J$ for an expression $e$:

- **Two-satisfiability:** some finite $J$ has $e(J)\ne\varnothing$ and
  $|\operatorname{adom}(J)|\ge 2$.
- **$ab$-satisfiability:** for fixed distinct IRIs $a,b$, some finite $J$ has
  $e(J)\ne\varnothing$ and $\{a,b\}\subseteq\operatorname{adom}(J)$.

The restrictions concern the input relation $J$, not the output $e(J)$.

## Depends on

- [Finite satisfiability in the Downward Algebra](finite-satisfiability.md)
- [Active domain of a set of tuples](../../relational-algebra/adom.md)
- [RDF graphs](rdf-graphs.md)

## Proof depends on

None.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §§4.3–4.4, pp. 416–417; §4.1, p. 415, just before Lemma 16 (distinctness of the constants).
