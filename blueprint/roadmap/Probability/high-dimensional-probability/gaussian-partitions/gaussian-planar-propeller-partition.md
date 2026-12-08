# The three closed propeller sectors form a Gaussian partition

Let $d\ge2$ and $k\ge3$ be integers. For $x\in\mathbb R^d$ write $u=x_1$ and $v=x_2$. With respect to the standard Gaussian measure $\gamma_d$, the following $k$ measurable cells form a partition almost everywhere:

- $A_0=\{x: |v|\le\sqrt3\,u\}$;
- $A_1=\{x: v\ge0,\ v\ge\sqrt3\,u\}$;
- $A_2=\{x: v\le0,\ -v\ge\sqrt3\,u\}$;
- $A_i=\varnothing$ for $3\le i<k$.

All three nonempty cells contain their boundary rays. The assertion is that almost every point belongs to exactly one cell, not that the closed cells are disjoint everywhere.

## Depends on

- [First moments of Gaussian partitions](gaussian-partition-moment.md).

## Proof

These are inverse images of closed subsets of the plane under coordinate projection, or empty sets. The three planar sectors have opening $2\pi/3$, cover the plane, and are disjoint off their three boundary rays. The projection onto the first two coordinates has the standard planar Gaussian law, which has a density and gives the union of the rays measure zero. The other coordinates are unrestricted.

## Sources

- OpenAI Math, [`GaussianPropeller.lean` at the pinned version](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianPropeller.lean#L27-L40), the partition clause of the attainment statement in `all_partitions`.
- [Implementation of the partition clause](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianPropeller/Attainment.lean#L266-L275), with [extension by empty cells](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GaussianPropeller/Attainment.lean#L321-L327).
- The [comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GaussianPropeller.json) names the theorem `OAI.GaussianPropeller.all_partitions` and allows only `propext`, `Quot.sound`, and `Classical.choice`. The [cert-machine verification record, `GaussianPropeller` entry](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json) and the [successful comparator job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38019899278/job/114118559857) document acceptance by both Lean’s kernel and nanoda at the pinned commit.
