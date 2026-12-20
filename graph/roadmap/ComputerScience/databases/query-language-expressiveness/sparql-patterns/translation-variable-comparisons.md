# Translation with variable comparisons

For every one-symbol Downward Algebra expression $e$ there are a pattern $P$ in
$\mathrm{SPARQL}(=,\ne)$ and two distinct output variables bound in every solution
of $P$ on every RDF graph. On each graph $G$ whose subject–object relation $J_G$
has at least two distinct values among its endpoints, the ordered pairs of output
values form exactly $e(J_G)$. The condition on endpoints applies only to this
second clause of the two-variable representation.

## Depends on

- [The one-symbol Downward Algebra](downward-algebra.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Two-variable representation of a Downward Algebra expression](two-variable-representation.md)

## Proof depends on

- [Removing compatible matches with variable comparisons](minus-variable-comparisons.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.2, Lemma 17, and §4.3, third paragraph, p. 416.
