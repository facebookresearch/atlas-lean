# Simple constraint graph

The simple constraint graph of a binary constraint satisfaction problem has the variables
as vertices. Distinct variables $x$ and $y$ are adjacent exactly when the arc list contains
$(x,y)$ or $(y,x)$, regardless of which value pairs the constraint allows. Repeated arcs and
opposite orientations give a single edge. Self-arcs give no edge.

## Related topics

- [Binary constraint satisfaction problem](../../ac-3-algorithm/binary-csp.md)

## Sources

- V. Kumar, *Algorithms for Constraint-Satisfaction Problems: A Survey*, AI Magazine 13(1) (1992), p. 33 (variables and constraint arcs). Taking the underlying simple graph is the convention here. <https://ojs.aaai.org/aimagazine/index.php/aimagazine/article/download/976/894>
