# Width of a vertex in an ordering

Let $X$ be the finite variable set of a binary constraint satisfaction problem, with decidable
equality on $X$. An ordering $d$ gives each variable $x$ a distinct position $d(x)$, using all
integers from $0$ up to but not including $|X|$. The width at $x$ is the number of neighbours
$y$ of $x$ in the simple constraint graph for which $d(y)<d(x)$.

## Related topics

- [Binary constraint satisfaction problem](../../ac-3-algorithm/binary-csp.md)
- [Simple constraint graph](simple-constraint-graph.md)

## Sources

- V. Kumar, *Algorithms for Constraint-Satisfaction Problems: A Survey*, AI Magazine 13(1) (1992), p. 36 (vertex width), counting neighbours in the simple graph here. <https://ojs.aaai.org/aimagazine/index.php/aimagazine/article/download/976/894>
