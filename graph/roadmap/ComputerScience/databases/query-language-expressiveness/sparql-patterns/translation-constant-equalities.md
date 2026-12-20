# Translation with constant equalities

Fix distinct IRIs $a,b$. For every one-symbol Downward Algebra expression $e$
there are a pattern $P$ in $\mathrm{SPARQL}(=_c)$ and two distinct output variables
bound in every solution of $P$ on every RDF graph. On each graph $G$ in which both
$a$ and $b$ occur as endpoints of the subject–object relation $J_G$, the ordered
pairs of output values form exactly $e(J_G)$. The condition on endpoints applies
only to this second clause of the two-variable representation.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [The one-symbol Downward Algebra](downward-algebra.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Two-variable representation of a Downward Algebra expression](two-variable-representation.md)

## Proof depends on

- [Removing compatible matches with constant equalities](minus-constant-equalities.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, p. 415 (distinct constants), §4.2, Lemma 17, p. 416, and §4.4, first and third paragraphs, p. 417.
