# Affine categorical moduli spaces of well-nigh affine stacks

Let $\mathcal{X}$ be a [well-nigh affine algebraic stack](well-nigh-affine-algebraic-stacks.md). There exist an affine scheme $M$ and a morphism $f \colon \mathcal{X} \to M$ which is a [uniform categorical moduli space](categorical-and-coarse-moduli-spaces.md) in the category of affine schemes, meaning that for every [flat](../../schemes-and-morphisms/flat-morphism-of-schemes.md) morphism of affine schemes $M' \to M$, the morphism $M' \times_M \mathcal{X} \to M'$ is universal for morphisms from $M' \times_M \mathcal{X}$ to affine schemes. In addition, $f$ is quasi-compact and separated, and every base change $|\mathcal{Z} \times_M \mathcal{X}| \to |\mathcal{Z}|$ along a morphism $\mathcal{Z} \to M$ of [algebraic stacks](../../not-yet-classified/general-stack-geometry/is-artin-stack.md) is a [homeomorphism](../../../Topology/topological-spaces/homeomorphism.md) of underlying [topological spaces](../../../Topology/topological-spaces/topological-space.md) (that is, $f$ is a universal homeomorphism).

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md)

## Proof depends on

- [Finite locally free groupoid presentation of well-nigh affine stacks](finite-locally-free-groupoid-presentation-of-well-nigh-affine-stacks.md)
- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Integral algebra over a commutative ring: every element is a root of a monic polynomial](../../../RingTheory/integral-extensions/integral-extension.md)

## Expansion

- Prove that for a finite locally free [groupoid](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md) in affine schemes $(U, R, s, t, c)$ with $U = \operatorname{Spec}(A)$ and $R = \operatorname{Spec}(B)$, the ring $A$ is [integral](../../../RingTheory/integral-extensions/integral-extension.md) over the invariant subring $A^R = \{a \in A : s^*(a) = t^*(a)\}$ (The Stacks project authors, 2026, Tag 03BJ, Lemma 39.23.4).
- Prove that for a finite locally free groupoid in affine schemes $(U, R, s, t, c)$ with $U = \operatorname{Spec}(A)$, formation of the invariant subring $A^R$ commutes with flat base change of $A^R$ (The Stacks project authors, 2026, Tag 03BK, Lemma 39.23.5, part (3)).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUP](https://stacks.math.columbia.edu/tag/0DUP)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, definition of a universal homeomorphism ([Tag 0CI7](https://stacks.math.columbia.edu/tag/0CI7)).
- The Stacks Project (commit `a04446e57ec1`), Groupoid Schemes, Section 39.23, Lemma 39.23.4 ([Tag 03BJ](https://stacks.math.columbia.edu/tag/03BJ)) and Lemma 39.23.5 ([Tag 03BK](https://stacks.math.columbia.edu/tag/03BK)).
