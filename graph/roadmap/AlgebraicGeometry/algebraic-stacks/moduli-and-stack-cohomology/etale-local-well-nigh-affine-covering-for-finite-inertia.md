# Étale-local well-nigh affine covering for finite inertia

Let $\mathcal{X}$ be an [algebraic stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md) with finite [inertia morphism](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md) $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$. Then $\mathcal{X}$ is covered by well-nigh affine stacks mapping to it étale-locally without changing inertia: there is a family $(g_i \colon \mathcal{X}_i \to \mathcal{X})_{i \in I}$ of separated étale morphisms of algebraic stacks, each representable by [algebraic spaces](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md), such that every $\mathcal{X}_i$ is [well-nigh affine](well-nigh-affine-algebraic-stacks.md), the natural morphism $\mathcal{I}_{\mathcal{X}_i} \to \mathcal{X}_i \times_{\mathcal{X}} \mathcal{I}_{\mathcal{X}}$ is an isomorphism for each $i$, and the images $|g_i|(|\mathcal{X}_i|)$ together cover the underlying [topological space](../../../Topology/topological-spaces/topological-space.md) $|\mathcal{X}|$ (here $|\mathcal{Y}|$ denotes the underlying space of an algebraic stack $\mathcal{Y}$ and $|g_i|$ the induced map).

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md)

## Expansion

- Define an étale morphism $h \colon \mathcal{X}' \to \mathcal{X}$ of algebraic stacks as a DM morphism (diagonal unramified) such that for every morphism $V \to \mathcal{X}$ from an algebraic space and every étale morphism $U \to V \times_{\mathcal{X}} \mathcal{X}'$ from an algebraic space, the composite $U \to V$ is an étale morphism of algebraic spaces (The Stacks project authors, 2026, Tag 04YW, Definition 101.4.1; Tag 0CIL, Definition 101.35.1; Tag 0CIQ, Lemma 101.35.5).

- Prove that if $\mathcal{X}$ is quasi-DM with separated diagonal and the automorphism group of $\mathcal{X}$ at $x \in |\mathcal{X}|$ is finite, then there is an étale morphism $g \colon \mathcal{U} = [U/R] \to \mathcal{X}$, representable by algebraic spaces, where $\mathcal{U}$ is presented by a groupoid scheme on affine schemes $U$ and $R$ whose source and target maps $s, t$ are finite, [flat](../../schemes-and-morphisms/flat-morphism-of-schemes.md) and locally of finite presentation ([quotient stack](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)), and a point $u \in |\mathcal{U}|$ over $x$ at which $g$ induces an isomorphism between automorphism groups (The Stacks project authors, 2026, Tag 0DU4, Lemma 101.32.4).
- Prove that for an unramified morphism $f \colon \mathcal{X} \to \mathcal{Y}$ representable by algebraic spaces whose target has proper inertia $\mathcal{I}_{\mathcal{Y}} \to \mathcal{Y}$, the locus of points $x \in |\mathcal{X}|$ where $f$ preserves automorphism groups is open in $|\mathcal{X}|$, and over the open substack $\mathcal{U} \subset \mathcal{X}$ it cuts out, the natural map $\mathcal{I}_{\mathcal{U}} \to \mathcal{U} \times_{\mathcal{Y}} \mathcal{I}_{\mathcal{Y}}$ is an isomorphism (The Stacks project authors, 2026, Tag 0DUA, Lemma 101.45.4).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUE](https://stacks.math.columbia.edu/tag/0DUE)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, Definition 101.4.1 ([Tag 04YW](https://stacks.math.columbia.edu/tag/04YW)), Definition 101.35.1 ([Tag 0CIL](https://stacks.math.columbia.edu/tag/0CIL)), Lemma 101.35.5 ([Tag 0CIQ](https://stacks.math.columbia.edu/tag/0CIQ)), Lemma 101.32.4 ([Tag 0DU4](https://stacks.math.columbia.edu/tag/0DU4)), and Lemma 101.45.4 ([Tag 0DUA](https://stacks.math.columbia.edu/tag/0DUA)).
