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

- Define an étale morphism $h \colon \mathcal{X}' \to \mathcal{X}$ of algebraic stacks as a morphism that is locally of finite presentation and such that for some (equivalently every) smooth surjective morphism $U \to \mathcal{X}$ from a scheme and smooth surjective morphism $V \to U \times_{\mathcal{X}} \mathcal{X}'$ from a scheme, the composition $V \to U$ is an étale morphism of schemes (used without proof in The Stacks project authors, 2026, Tag 0DUE).

- Prove that if $\mathcal{X}$ is quasi-DM with separated diagonal and the automorphism group of $\mathcal{X}$ at $x \in |\mathcal{X}|$ is finite, then there is an étale morphism $g \colon \mathcal{U} = [U/R] \to \mathcal{X}$, representable by algebraic spaces, and a point $u \in |\mathcal{U}|$ over $x$ at which $g$ induces an isomorphism between automorphism groups (The Stacks project authors, 2026, Tag 0DU4, Lemma 101.32.4).
- Prove that if $f \colon \mathcal{X} \to \mathcal{Y}$ is representable by algebraic spaces and unramified and $\mathcal{I}_{\mathcal{Y}} \to \mathcal{Y}$ is proper, then the set of $x \in |\mathcal{X}|$ at which $f$ induces an isomorphism between automorphism groups is open, and on the corresponding open substack $\mathcal{U}$ the map $\mathcal{I}_{\mathcal{U}} \to \mathcal{U} \times_{\mathcal{Y}} \mathcal{I}_{\mathcal{Y}}$ is an isomorphism (The Stacks project authors, 2026, Tag 0DUA, Lemma 101.45.4).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUE](https://stacks.math.columbia.edu/tag/0DUE)).
