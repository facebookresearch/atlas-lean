# Affine categorical moduli spaces of well-nigh affine stacks

**Lemma.** Let $\mathcal{X}$ be a [well-nigh affine algebraic stack](well-nigh-affine-algebraic-stacks.md). There exist an affine scheme $M$ and a morphism $f \colon \mathcal{X} \to M$ which is a [uniform categorical moduli space](categorical-and-coarse-moduli-spaces.md) in the category of affine schemes, meaning that for every flat morphism of affine schemes $M' \to M$, the morphism $M' \times_M \mathcal{X} \to M'$ is universal for morphisms from $M' \times_M \mathcal{X}$ to affine schemes. Moreover, $f$ is separated, quasi-compact, and a universal homeomorphism, meaning that for every morphism of algebraic stacks $\mathcal{Z} \to M$, the base-changed map $|\mathcal{Z} \times_M \mathcal{X}| \to |\mathcal{Z}|$ on underlying topological spaces is a homeomorphism.

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)

## Proof depends on

- Tag 0DUP: the affine-scheme universal property, its flat-base-change compatibility, and the stated morphism properties.

## Expansion

Specify and justify the invariant-subring construction for a finite locally free groupoid presentation, including its compatibility with flat base change and the three morphism properties. The existence statement does not specify that construction; no finite-group presentation is asserted.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUP](https://stacks.math.columbia.edu/tag/0DUP)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, definition of a universal homeomorphism ([Tag 0CI7](https://stacks.math.columbia.edu/tag/0CI7)).
