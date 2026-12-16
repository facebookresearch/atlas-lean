# Bernoulli factors from Rokhlin entropy

Let $G$ be a countably infinite [group](../../../GroupTheory/group-basics/group.md) and let $G\curvearrowright(X,\mu)$ be a free ergodic probability-measure-preserving [action](../../../GroupTheory/permutation-groups/group-actions/group-action.md) on a [probability space](../../../Probability/foundations/probability-measures/is-probability-measure.md) $(X,\mu)$.

Let $(L,\lambda)$ be a probability space, write $h_G(X,\mu)$ for the action's Rokhlin entropy, and let $\mathrm H(L,\lambda)$ be its [base Shannon entropy](shannon-entropy-of-a-base-space.md). If

$$
\mathrm H(L,\lambda)\leq h_G(X,\mu),
$$

then $G\curvearrowright(X,\mu)$ factors onto the [Bernoulli shift](bernoulli-shift-over-a-countable-group.md) $G\curvearrowright(L^G,\lambda^G)$.

## Expansion

- Define a probability-measure-preserving action $G\curvearrowright(X,\mu)$ of a countable group $G$ as a Borel action of $G$ on a standard probability space $(X,\mu)$ with $\mu(g\cdot A)=\mu(A)$ for every $g\in G$ and every Borel set $A\subseteq X$ (used without definition in Seward, 2019, §2).
- Define a probability-measure-preserving action $G\curvearrowright(X,\mu)$ to be free when $\mathrm{Stab}(x)=\{g\in G:g\cdot x=x\}$ is trivial for $\mu$-almost every $x$ (used without definition in Seward, 2019, §2).
- Define a probability-measure-preserving action $G\curvearrowright(X,\mu)$ to be ergodic when every $G$-invariant Borel set is $\mu$-null or $\mu$-conull (Seward, 2019, §2).
- Define a factor map from $G\curvearrowright(X,\mu)$ to a probability-measure-preserving action $G\curvearrowright(Y,\nu)$ as a $G$-equivariant Borel map $\varphi:X\to Y$, defined $\mu$-almost everywhere, with $\varphi_*\mu=\nu$ (Seward, 2019, §2).
- Define the Rokhlin entropy of an ergodic probability-measure-preserving action $G\curvearrowright(X,\mu)$ as $h_G(X,\mu)=\inf\{\mathrm H(\alpha):\alpha$ a countable Borel partition of $X$ with $\mathcal B(X)\subseteq\sigma\text{-alg}_G(\alpha)\}$, where $\sigma\text{-alg}_G(\alpha)$ is the smallest $G$-invariant $\sigma$-algebra containing $\alpha$ and $\mathrm H(\alpha)=\sum_{A\in\alpha}-\mu(A)\log\mu(A)$ (Seward, 2019, Introduction).
- Prove that a free probability-measure-preserving action of a countably infinite group is aperiodic and that its [stabilizer](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) type is the point mass at the trivial [subgroup](../../../GroupTheory/group-basics/subgroup.md) (not covered in Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, 2019).
- Prove that the factor exists for a base $(L,\lambda)$ that is not countably supported, given that it exists for every countably supported base whose Shannon entropy is at most $h_G(X,\mu)$ (Seward, 2019, proof of Theorem 9.3).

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
