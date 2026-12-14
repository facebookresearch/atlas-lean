# Constraint graph, orderings and width

Let $P$ be a [binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md) with a finite set $X$ of
variables. Its *constraint graph* is the simple graph on $X$ in which two distinct variables $x$ and $y$ are adjacent
when $(x, y)$ or $(y, x)$ is one of the arcs of $P$: repeated and reversed arcs give one edge, an arc from a variable to
itself gives none, and the graph depends only on the list of arcs, not on which pairs of values the constraints allow.
An *ordering* of the variables is a bijection $d$ from $X$ to $\{0, \dots, |X| - 1\}$ (the empty set if $X$ is empty). The *width* of a variable $x$ in
$d$ is the number of neighbours $y$ of $x$ in the constraint graph with $d(y) < d(x)$, the width of $d$ is the maximum
of the widths of the variables ($0$ when there are no variables), and the *width* of the constraint graph is the
minimum of the widths of all orderings. Only edges of the constraint graph count: unlike the
[induced width](../../machine-learning/probabilistic-graphical-models/induced-width-of-an-ordering.md), no fill edges
are added between earlier neighbours.

## Related topics

- [Induced width of an ordering](../../machine-learning/probabilistic-graphical-models/induced-width-of-an-ordering.md)
- [Width zero](constraint-width-eq-zero-iff.md): the ordinary width is zero exactly when the constraint graph has no edges, including when it has no vertices.
- [Forests have ordinary width at most one](constraint-width-le-one-of-is-acyclic.md)

## Sources

- V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992) 32–44: width of a vertex, of an ordered constraint graph and of a constraint graph (p. 36); trees have width $1$ (p. 37). <http://cse.unl.edu/~choueiry/Documents/kumar-survey.pdf>
