# Strong k-consistency

Let a constraint network have variables with finite domains and constraints on subsets of variables.
For $j \ge 2$ the network is $j$-consistent if, for every set of $j - 1$ distinct variables, every
assignment to them that satisfies all constraints among them extends to any further variable by a value
satisfying all constraints among the $j$ variables; it is $1$-consistent if every
variable has a value satisfying its unary constraints, which in particular requires a nonempty domain.
The network is strongly $k$-consistent if it is $j$-consistent for every $j \le k$. For binary networks in
which every domain is nonempty and node consistency holds (every domain value satisfies the unary
constraints), arc consistency coincides with strong $2$-consistency; without the node-consistency and nonempty-domain conditions they differ (an isolated
variable with empty domain is vacuously arc consistent but not $1$-consistent).

## Remarks

For binary constraint networks, [strong k-consistency of a binary CSP](strongly-kconsistent.md) states the notion with domains given explicitly.

## Expansion

This node states a precise definition. A good expansion adds a page for the pending prerequisite below and links it under the dependency sections.

- Statement prerequisite: constraint networks with finite domains and constraints of arbitrary arity given as relations (tables) on their scopes, with their primal (constraint) graph.

## Depends on

- [Binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)

## Proof depends on

None.

## Related topics

- [Simple constraint graph](constraint-graphs-and-orderings/simple-constraint-graph.md)
- [Ordinary width of a constraint graph](constraint-graphs-and-orderings/constraint-width.md)

## Sources

- V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992) 32–44: $K$-consistency and strong $K$-consistency (p. 36). The survey states that node consistency is strong $1$-consistency and arc consistency is strong $2$-consistency without the domain conditions above. <https://ojs.aaai.org/aimagazine/index.php/aimagazine/article/download/976/894>
