# A compact-uniform limit of planar harmonic functions is harmonic

Let $U\subseteq\mathbb C$ be open. Suppose $u_j:U\to\mathbb R$ are harmonic and converge uniformly on each compact subset of $U$ to a real-valued function $u$. Then $u$ is harmonic on $U$.

## Depends on

- [Is Harmonic On](../../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Continuous functions with the mean-value property are smooth and harmonic](../../regularity-of-harmonic-functions/mean-value-property-implies-smooth-and-harmonic.md): the locally uniform limit retains the circle mean-value equalities.
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md): localize to compact neighborhoods to get continuity of the limit.
- [Mean-value property of harmonic functions, and its converse](../harmonic-on-nhd-iff-forall-average-close.md): on a circle whose closed disc is contained in $U$, use the forward planar statement for each $u_j$, not the $C^2$ converse for the limit.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on each fixed circle, uniform convergence gives an eventual constant bound on the angle integrands over $[-\pi,\pi]$, so their averages converge to the average of $u$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.2.2, Theorem 7.2.6, p. 178; Theorem 7.2.5 on p. 177 supplies the circle mean-value characterization.
