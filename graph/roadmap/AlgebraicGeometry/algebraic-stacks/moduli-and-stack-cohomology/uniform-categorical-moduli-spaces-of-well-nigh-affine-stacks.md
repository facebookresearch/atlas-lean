# Uniform categorical moduli spaces of well-nigh affine stacks

Let $\mathcal{X}$ be an [algebraic stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md) that is [well-nigh affine](well-nigh-affine-algebraic-stacks.md). Fix $f \colon \mathcal{X} \to M$ given by the [affine categorical moduli-space lemma](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md). Then $f$ is a [uniform categorical moduli space](categorical-and-coarse-moduli-spaces.md) in the category of algebraic spaces: for every flat morphism of algebraic spaces $M' \to M$, the morphism $M' \times_M \mathcal{X} \to M'$ is universal for morphisms to algebraic spaces.

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Finite locally free groupoid presentation of well-nigh affine stacks](finite-locally-free-groupoid-presentation-of-well-nigh-affine-stacks.md)
- [Étale descent between well-nigh affine stacks](etale-descent-between-well-nigh-affine-stacks.md)
- [Affine categorical moduli spaces of well-nigh affine stacks](affine-categorical-moduli-spaces-of-well-nigh-affine-stacks.md)
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md)

## Expansion

- Prove that if $\mathcal{X}$ is well-nigh affine, $f \colon \mathcal{X} \to M$ is the morphism of the affine categorical moduli-space lemma, and $g \colon \mathcal{X} \to Y$ is a morphism to an algebraic space $Y$, then every point of $M$ admits an [étale](../../schemes-and-morphisms/etale-morphism-of-schemes.md) neighborhood $M' \to M$ such that the composite $M' \times_M \mathcal{X} \to \mathcal{X} \to Y$ factors through $M'$ (by a morphism from $M'$ to an affine scheme étale over $Y$) (The Stacks project authors, 2026, Tag 0DUR, proof).

- Prove that a well-nigh affine algebraic stack which is an algebraic space is affine, and that an algebraic stack with an affine morphism to a well-nigh affine stack is well-nigh affine (The Stacks project authors, 2026, Tag 0DUN).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUR](https://stacks.math.columbia.edu/tag/0DUR)).
- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUN](https://stacks.math.columbia.edu/tag/0DUN)).
