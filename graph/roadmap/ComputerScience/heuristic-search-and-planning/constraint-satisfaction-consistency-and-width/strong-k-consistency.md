# Strong k-consistency

Let a constraint network have variables with finite domains and constraints on subsets of variables.
For $j \ge 2$ the network is $j$-consistent if, for every set of $j - 1$ distinct variables, every
assignment to them that satisfies all constraints among them extends to any further variable by a value
satisfying all constraints among the $j$ variables; it is $1$-consistent if every
variable has a value satisfying its unary constraints, which in particular requires a nonempty domain.
The network is strongly $k$-consistent if it is $j$-consistent for every $j \le k$.

For binary networks with nonempty, node-consistent domains (every domain value satisfies the
unary constraints), [strong $2$-consistency implies arc consistency](arc-consistency-from-strong-2-consistency.md).
The converse holds when the constraints are symmetric
and every listed arc has its reverse listed, by the Lean theorem
`Cslib.Algorithms.Lean.ArcConsistency.arcConsistent_iff_stronglyKConsistent_two`.
The converse can fail for [symmetric constraints with a missing reverse arc](arc-consistency-with-a-missing-reverse-arc.md)
or for [asymmetric constraints with both arcs listed](arc-consistency-with-asymmetric-constraints.md).
The domain assumptions also matter. An isolated variable with empty domain is vacuously
arc consistent but fails $1$-consistency.

## Remarks

For binary constraint networks, [strong k-consistency of a binary CSP](strongly-kconsistent.md) states the notion with domains given explicitly.

## Expansion

Constraint networks with constraints of arbitrary arity are the [well-scoped factors](../../machine-learning/probabilistic-graphical-models/variable-elimination-and-belief-propagation/well-scoped.md) with values in the
[Boolean semiring](bool-semiring.md), one for each constraint, and their constraint graph is the [primal graph](../../machine-learning/probabilistic-graphical-models/variable-elimination-and-belief-propagation/primal-graph.md) of these
factors. A good expansion first compares the definitions on this page with the cited survey, and then states them for such
networks of factors, with the binary case as a special case.

## Depends on

- [Binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)
- [Arc consistency from strong 2-consistency](arc-consistency-from-strong-2-consistency.md)
- [Arc consistency with a missing reverse arc](arc-consistency-with-a-missing-reverse-arc.md)
- [Arc consistency with asymmetric constraints](arc-consistency-with-asymmetric-constraints.md)
- [Factor](../../machine-learning/probabilistic-graphical-models/variable-elimination-and-belief-propagation/factor.md)
- [Well-scoped factor](../../machine-learning/probabilistic-graphical-models/variable-elimination-and-belief-propagation/well-scoped.md)
- [OR/AND Boolean semiring](bool-semiring.md)
- [Primal graph](../../machine-learning/probabilistic-graphical-models/variable-elimination-and-belief-propagation/primal-graph.md)

## Proof depends on

None.

## Related topics

- [Simple constraint graph](constraint-graphs-and-orderings/simple-constraint-graph.md)
- [Ordinary width of a constraint graph](constraint-graphs-and-orderings/constraint-width.md)

## Sources

- V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992) 32–44: $K$-consistency and strong $K$-consistency (p. 36). The survey states that node consistency is strong $1$-consistency and arc consistency is strong $2$-consistency without the domain conditions above. <https://ojs.aaai.org/aimagazine/index.php/aimagazine/article/download/976/894>
