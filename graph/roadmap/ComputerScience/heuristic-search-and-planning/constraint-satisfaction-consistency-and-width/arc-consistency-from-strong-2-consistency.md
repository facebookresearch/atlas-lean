# Arc consistency from strong 2-consistency

Let $P$ be a [binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)
with variable set $X$ and value set $D$. Assume equality on $X$ is decidable. Give each
$x \in X$ a finite nonempty domain $\mathrm{dom}(x) \subseteq D$, and assume these domains
are [node consistent](node-consistent.md) for $P$. Thus each listed self-arc $(x,x)$
allows $(a,a)$ for every $a \in \mathrm{dom}(x)$.

If $P$ is [strongly $2$-consistent](strongly-kconsistent.md) within these domains, then
every listed arc $(x,y)$ is [consistent](../ac-3-algorithm/arc-consistent.md). For each
$a \in \mathrm{dom}(x)$ there is a $b \in \mathrm{dom}(y)$ such that the constraint on
$(x,y)$ allows the pair $(a,b)$. This includes self-arcs. If the arc list is empty,
the conclusion holds vacuously.

## Depends on

- [Binary constraint satisfaction problem](../ac-3-algorithm/binary-csp.md)
- [Node consistency](node-consistent.md)
- [Strong k-consistency of a binary CSP](strongly-kconsistent.md)
- [Arc consistency](../ac-3-algorithm/arc-consistent.md)

## Proof depends on

- [k-consistency](kconsistent.md)
- [Partial solution](is-partial-solution.md)

## Expansion

Check that node consistency supplies support on every listed self-arc and makes each
single-variable assignment within its domain a partial solution. For distinct endpoints,
check that extending this assignment by $2$-consistency supplies support on the listed
arc without assuming symmetry or a reverse arc.

Compare the definitions of node, arc and strong $2$-consistency with those in
V. Kumar, *Algorithms for constraint-satisfaction problems: a survey*, AI Magazine 13(1) (1992), 32–44, p. 36 (not read; unverified).

## Related topics

Under the same domain assumptions, the converse holds when $P$ is
[symmetric](../ac-3-algorithm/symmetric.md) and the reverse of every listed arc is listed.
This is the converse direction of the Lean theorem
`Cslib.Algorithms.Lean.ArcConsistency.arcConsistent_iff_stronglyKConsistent_two` in
`CSLibExt.Algorithms.Lean.CSP.StrongConsistency`. Each assumption on the arcs matters.

- [A missing reverse arc can prevent the converse](arc-consistency-with-a-missing-reverse-arc.md)
- [Asymmetric constraints can prevent the converse](arc-consistency-with-asymmetric-constraints.md)

## Sources

- The linked pages supply the definitions. The implication and its proof are derived here.
