# Bernoulli shift over a countable group

Let $G$ be a countable [group](../../../GroupTheory/group-basics/group.md) and let $(L,\lambda)$ be a [probability space](../../../Probability/foundations/probability-measures/is-probability-measure.md). The Bernoulli shift over $G$ with base $(L,\lambda)$ is the product probability space $(L^G,\lambda^G)$ with the left [action](../../../GroupTheory/permutation-groups/group-actions/group-action.md) $G\curvearrowright L^G$ defined by

$$
(g\cdot x)(t)=x(g^{-1}t)
$$

for $g,t\in G$ and $x\in L^G$. Here $L^G$ is the space of functions from $G$ to $L$, and $\lambda^G$ is the product probability measure.

## Depends on

- [Group](../../../GroupTheory/group-basics/group.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

None.

## Related results

- [The two-sided left shift](../mixing/two-sided-shift.md)
- [Shift action on configurations over a group](../factors-of-bernoulli-shifts/shift.md)

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101; [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), Introduction, arXiv PDF p. 1; §3.
