# Separated étale descent over well-nigh affine stacks

**Lemma.** Let $\mathcal{X}$ be a [well-nigh affine algebraic stack](well-nigh-affine-algebraic-stacks.md), and let $h \colon \mathcal{X}' \to \mathcal{X}$ be an [étale](../artin-and-deligne-mumford-stacks/properties-of-morphisms-smooth-local-on-source-and-target.md), separated morphism of algebraic stacks which induces isomorphisms on automorphism groups, meaning that the natural morphism from the inertia stack of $\mathcal{X}'$ to the pullback of the inertia stack of $\mathcal{X}$ is an isomorphism. Fix $f \colon \mathcal{X} \to M$ given by the [affine categorical moduli-space lemma](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md). There exist a scheme $M'$, a separated [étale morphism](../../schemes-and-morphisms/etale-morphism-of-schemes.md) $q \colon M' \to M$, and a morphism $f' \colon \mathcal{X}' \to M'$ such that $f \circ h=q \circ f'$ and the resulting square is cartesian; equivalently,

$$
\mathcal{X}' \cong M' \times_M \mathcal{X}
$$

over $\mathcal{X}$ and $M'$.

## Depends on

- [Properties of morphisms of algebraic stacks smooth-local on source and target](../artin-and-deligne-mumford-stacks/properties-of-morphisms-smooth-local-on-source-and-target.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)
- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Inertia stack and relative inertia of an algebraic stack](../artin-and-deligne-mumford-stacks/inertia-stack-of-an-algebraic-stack.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)

## Proof depends on

- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- Tag 0DUS: construction of the scheme $M'$, separated étale descent, and cartesianness.

## Expansion

Construct $M'$ as a scheme, establish that $q$ is separated and étale, and establish cartesianness under the automorphism-group hypothesis.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUS](https://stacks.math.columbia.edu/tag/0DUS)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, inertia formulation of inducing isomorphisms on automorphism groups ([Tag 0DTW](https://stacks.math.columbia.edu/tag/0DTW)).
