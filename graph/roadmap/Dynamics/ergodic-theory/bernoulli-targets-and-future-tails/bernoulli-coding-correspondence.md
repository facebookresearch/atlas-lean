# Bernoulli coding correspondence

Let $G\curvearrowright(X,\mu)$ be an aperiodic probability-measure-preserving [action](../../../GroupTheory/permutation-groups/group-actions/group-action.md) of a countable [group](../../../GroupTheory/group-basics/group.md) $G$ on a [probability space](../../../Probability/foundations/probability-measures/is-probability-measure.md) $(X,\mu)$. Write $\operatorname{Stab}(x)=\{g\in G:g\cdot x=x\}$ for the [stabilizer](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) of $x$, let $\theta$ be the stabilizer type of the action, and let

$$
\mu=\int_{\Gamma\leq G}\mu_\Gamma\,d\theta(\Gamma)
$$

be the disintegration of $\mu$ with respect to the stabilizer map.

Let $G\curvearrowright(Y,\nu)$ be a factor via $f:X\to Y$. Set $\nu_\Gamma=f_*(\mu_\Gamma)$ and $\mathcal F=f^{-1}(\mathcal B(Y))$, where $\mathcal B(Y)$ is the [Borel $\sigma$-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) of $Y$.

Fix a non-trivial, possibly uncountable probability space $(L,\lambda)$, and let $\beta$ be its [partition](../../../SetTheory/sets-functions-relations/set-partition.md) into points. Use the left-action convention of the [Bernoulli shift](bernoulli-shift-over-a-countable-group.md).

The following classes of objects are in one-to-one correspondence:

1. $G$-equivariant maps $q:X\to L^G$ for which $q\times f$ is a factor map onto

   $$
   G\curvearrowright\left(L^G\times Y,\int_{\Gamma\leq G}
   \lambda^{\Gamma\backslash G}\times\nu_\Gamma\,d\theta(\Gamma)\right).
   $$

2. Borel measure-preserving maps $Q:(X,\mu)\to(L,\lambda)$ such that $\alpha=Q^{-1}(\beta)$ is $G$-Bernoulli over $\mathcal F$.

The correspondence is given by

$$
q(x)(g)=Q(g^{-1}\cdot x)
$$

for $g\in G$ and $x\in X$.

## Expansion

- Define probability-measure-preserving actions of a countable group, aperiodic actions and factors of such actions (Seward, §2).
- Define the [stabilizer](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md) type of a probability-measure-preserving action and the measures $\lambda^{\Gamma\backslash G}$ on $L^G$ (Seward, §3).
- Define a partition that is $G$-Bernoulli over a $G$-invariant sub-$\sigma$-algebra (Seward, Definition 3.2).

## Depends on

- [Bernoulli shift over a countable group](bernoulli-shift-over-a-countable-group.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Action of a monoid or a group on a set](../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Stabilizer of a point under a group action](../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Partition of a set into nonempty pairwise disjoint blocks](../../../SetTheory/sets-functions-relations/set-partition.md)

## Proof depends on

None.

## Sources

- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101; [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), §3, Lemma 3.3 and its proof, arXiv PDF pp. 10–11; §2, arXiv PDF p. 8; Definition 3.2, arXiv PDF p. 10.
