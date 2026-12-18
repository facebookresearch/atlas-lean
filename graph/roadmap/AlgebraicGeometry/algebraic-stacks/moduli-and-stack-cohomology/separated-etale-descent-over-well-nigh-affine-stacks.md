# Separated étale descent over well-nigh affine stacks

Let $\mathcal{X}$ be a [well-nigh affine algebraic stack](well-nigh-affine-algebraic-stacks.md), and let $h \colon \mathcal{X}' \to \mathcal{X}$ be an étale, separated morphism of [algebraic stacks](../../not-yet-classified/general-stack-geometry/is-artin-stack.md) which induces isomorphisms on automorphism groups, meaning that the natural morphism from the [inertia stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md) of $\mathcal{X}'$ to the pullback of the inertia stack of $\mathcal{X}$ is an isomorphism. Fix $f \colon \mathcal{X} \to M$ given by the [affine categorical moduli-space lemma](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md). There exist a scheme $M'$, a separated [étale morphism](../../schemes-and-morphisms/etale-morphism-of-schemes.md) $q \colon M' \to M$, and a morphism $f' \colon \mathcal{X}' \to M'$ such that $f \circ h=q \circ f'$ and the resulting square is cartesian.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Étale descent between well-nigh affine stacks](etale-descent-between-well-nigh-affine-stacks.md)
- [Uniform categorical moduli spaces of well-nigh affine stacks](uniform-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)

## Expansion

- Define an étale morphism $h \colon \mathcal{X}' \to \mathcal{X}$ of algebraic stacks as a DM morphism (diagonal unramified) such that for every morphism $V \to \mathcal{X}$ from an [algebraic space](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md) and every étale morphism $U \to V \times_{\mathcal{X}} \mathcal{X}'$ from an algebraic space, the composite $U \to V$ is an étale morphism of algebraic spaces (The Stacks project authors, 2026, Tag 04YW, Definition 101.4.1; Tag 0CIL, Definition 101.35.1; Tag 0CIQ, Lemma 101.35.5).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUS](https://stacks.math.columbia.edu/tag/0DUS)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, inertia formulation of inducing isomorphisms on automorphism groups ([Tag 0DU9](https://stacks.math.columbia.edu/tag/0DU9)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, Definition 101.4.1 ([Tag 04YW](https://stacks.math.columbia.edu/tag/04YW)), Definition 101.35.1 ([Tag 0CIL](https://stacks.math.columbia.edu/tag/0CIL)) and Lemma 101.35.5 ([Tag 0CIQ](https://stacks.math.columbia.edu/tag/0CIQ)).
