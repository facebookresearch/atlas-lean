# A compact-uniform limit of planar harmonic functions is harmonic

Let $U\subseteq\mathbb C$ be open. Suppose $u_j:U\to\mathbb R$ are harmonic and converge uniformly on each compact subset of $U$ to a real-valued function $u$. Then $u$ is harmonic on $U$.

## Depends on

- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)
- [Compact space](../../../../Topology/topological-spaces/compact-space.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md): localize to compact neighborhoods to get continuity of the limit.
- [Mean-value property of harmonic functions, and its converse](../harmonic-on-nhd-iff-forall-average-close.md): on a circle whose closed disc is contained in $U$, use the forward planar statement for each $u_j$, not the $C^2$ converse for the limit.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on each fixed circle, uniform convergence gives an eventual constant bound on the angle integrands over $[-\pi,\pi]$, so their averages converge to the average of $u$.

## Expansion

Attach the continuous-function converse in Lebl, Theorem 7.2.5, p. 177: the local circle mean-value equalities inherited by the continuous limit imply harmonicity without first assuming that the limit is twice differentiable (Theorem 7.2.6, p. 178).

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.2.2, Theorem 7.2.6, p. 178; Theorem 7.2.5 on p. 177 supplies the circle mean-value characterization.
