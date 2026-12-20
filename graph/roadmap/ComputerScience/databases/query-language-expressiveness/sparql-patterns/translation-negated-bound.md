# Translation with negated bound tests

For every one-symbol Downward Algebra expression $e$ there are a pattern $P$ in
$\mathrm{SPARQL}(\neg\mathrm{bound})$ and two distinct output variables satisfying
the two-variable representation of $e$ on **all** RDF graphs. Both variables are
bound in every solution, and on each graph $G$ the set of their ordered pairs
of values is $e(J_G)$, where $J_G$ is the subject–object relation of $G$.

## Depends on

- [The one-symbol Downward Algebra](downward-algebra.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Two-variable representation of a Downward Algebra expression](two-variable-representation.md)

## Proof depends on

- [Removing compatible matches with a negated bound test](minus-negated-bound.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.2, pp. 415–416, Lemma 17.
