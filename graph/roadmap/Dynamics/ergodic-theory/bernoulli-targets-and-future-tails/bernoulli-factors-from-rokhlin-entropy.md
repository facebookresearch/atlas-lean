# Bernoulli factors from Rokhlin entropy

Let $G$ be a countably infinite [group](../../../GroupTheory/group-basics/group.md) and let $G\curvearrowright(X,\mu)$ be a free ergodic probability-measure-preserving [action](../../../GroupTheory/permutation-groups/group-actions/group-action.md) on a [probability space](../../../Probability/foundations/probability-measures/is-probability-measure.md) $(X,\mu)$.

Let $(L,\lambda)$ be a probability space, write $h_G(X,\mu)$ for the action's Rokhlin entropy, and let $\mathrm H(L,\lambda)$ be its [base Shannon entropy](shannon-entropy-of-a-base-space.md). If

$$
\mathrm H(L,\lambda)\leq h_G(X,\mu),
$$

then $G\curvearrowright(X,\mu)$ factors onto the [Bernoulli shift](bernoulli-shift-over-a-countable-group.md) $G\curvearrowright(L^G,\lambda^G)$.

## Expansion

- Define free actions, ergodic probability-measure-preserving actions and factors of such actions (Seward, §2).
- Define the Rokhlin entropy $h_G(X,\mu)$ of an ergodic probability-measure-preserving action (Seward, Introduction).
- Prove that a free probability-measure-preserving action of a countably infinite group is aperiodic and that its [stabilizer](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) type is the point mass at the trivial [subgroup](../../../GroupTheory/group-basics/subgroup.md) (not covered in Seward).
- Prove that the factor exists for a base $(L,\lambda)$ that is not countably supported, given that it exists for every countably supported base whose Shannon entropy is at most $h_G(X,\mu)$ (Seward, proof of Theorem 9.3).

## Depends on

- [Shannon entropy of a base space](shannon-entropy-of-a-base-space.md)
- [Bernoulli shift over a countable group](bernoulli-shift-over-a-countable-group.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Bernoulli coding correspondence](bernoulli-coding-correspondence.md)
- [Bernoulli partitions with prescribed distribution](bernoulli-partitions-with-prescribed-distribution.md)

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101; [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), Theorem 1.1, arXiv PDF p. 4.
