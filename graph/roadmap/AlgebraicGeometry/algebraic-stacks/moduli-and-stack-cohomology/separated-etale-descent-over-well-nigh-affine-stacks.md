# Separated étale descent over well-nigh affine stacks

Let $\mathcal{X}$ be a [well-nigh affine algebraic stack](well-nigh-affine-algebraic-stacks.md), and let $h \colon \mathcal{X}' \to \mathcal{X}$ be an étale, separated morphism of algebraic stacks which induces isomorphisms on automorphism groups, meaning that the natural morphism from the [inertia stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md) of $\mathcal{X}'$ to the pullback of the inertia stack of $\mathcal{X}$ is an isomorphism. Fix $f \colon \mathcal{X} \to M$ given by the [affine categorical moduli-space lemma](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md). There exist a scheme $M'$, a separated [étale morphism](../../schemes-and-morphisms/etale-morphism-of-schemes.md) $q \colon M' \to M$, and a morphism $f' \colon \mathcal{X}' \to M'$ such that $f \circ h=q \circ f'$ and the resulting square is cartesian.

## Depends on

- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)

## Proof depends on

- [Étale descent between well-nigh affine stacks](etale-descent-between-well-nigh-affine-stacks.md)
- [Uniform categorical moduli spaces of well-nigh affine stacks](uniform-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)

## Expansion

- Define an étale morphism $h \colon \mathcal{X}' \to \mathcal{X}$ of algebraic stacks as a morphism that is locally of finite presentation and such that for some (equivalently every) smooth surjective morphism $U \to \mathcal{X}$ from a scheme and smooth surjective morphism $V \to U \times_{\mathcal{X}} \mathcal{X}'$ from a scheme, the composition $V \to U$ is an étale morphism of schemes (used without proof in The Stacks project authors, 2026, Tag 0DUS).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUS](https://stacks.math.columbia.edu/tag/0DUS)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, inertia formulation of inducing isomorphisms on automorphism groups ([Tag 0DU9](https://stacks.math.columbia.edu/tag/0DU9)).
