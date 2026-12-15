# Étale-local well-nigh affine covering for finite inertia

Let $\mathcal{X}$ be an algebraic stack with finite [inertia morphism](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md) $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$. There exist a set $I$ and morphisms of algebraic stacks $g_i \colon \mathcal{X}_i \to \mathcal{X}$ for $i \in I$ such that:

1. $|\mathcal{X}|=\bigcup_{i\in I}|g_i|(|\mathcal{X}_i|)$, where $|\mathcal{Y}|$ denotes the underlying [topological space](../../../Topology/topological-spaces/topological-space.md) of an algebraic stack $\mathcal{Y}$ and $|g_i|$ is the induced map.
2. Every $\mathcal{X}_i$ is [well-nigh affine](well-nigh-affine-algebraic-stacks.md).
3. The natural morphism $\mathcal{I}_{\mathcal{X}_i} \to \mathcal{X}_i \times_{\mathcal{X}} \mathcal{I}_{\mathcal{X}}$ is an isomorphism.
4. Every $g_i$ is representable by algebraic spaces, separated, and étale.

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)

## Proof depends on

None.

## Expansion

- Define étale morphism of algebraic stacks (used without definition in Stacks Project, Tag 0DUE).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUE](https://stacks.math.columbia.edu/tag/0DUE)).
