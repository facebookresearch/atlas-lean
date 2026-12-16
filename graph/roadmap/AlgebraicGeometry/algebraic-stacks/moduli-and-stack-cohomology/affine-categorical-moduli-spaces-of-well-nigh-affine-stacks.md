# Affine categorical moduli spaces of well-nigh affine stacks

Let $\mathcal{X}$ be a [well-nigh affine algebraic stack](well-nigh-affine-algebraic-stacks.md). There exist an affine scheme $M$ and a morphism $f \colon \mathcal{X} \to M$ which is a [uniform categorical moduli space](categorical-and-coarse-moduli-spaces.md) in the category of affine schemes, meaning that for every flat morphism of affine schemes $M' \to M$, the morphism $M' \times_M \mathcal{X} \to M'$ is universal for morphisms from $M' \times_M \mathcal{X}$ to affine schemes. Moreover, $f$ is separated, quasi-compact, and a universal homeomorphism, meaning that for every morphism of algebraic stacks $\mathcal{Z} \to M$, the base-changed map $|\mathcal{Z} \times_M \mathcal{X}| \to |\mathcal{Z}|$ on underlying [topological spaces](../../../Topology/topological-spaces/topological-space.md) is a [homeomorphism](../../../Topology/topological-spaces/homeomorphism.md).

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Categorical and coarse moduli spaces of algebraic stacks](categorical-and-coarse-moduli-spaces.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)

## Proof depends on

- [Finite locally free groupoid presentation of well-nigh affine stacks](finite-locally-free-groupoid-presentation-of-well-nigh-affine-stacks.md)

## Expansion

- Prove that for a finite locally free groupoid in affine schemes $(U, R, s, t, c)$ with $U = \operatorname{Spec}(A)$ and $R = \operatorname{Spec}(B)$, the ring $A$ is integral over the invariant subring $A^R = \{a \in A : s^*(a) = t^*(a)\}$ (The Stacks project authors, 2026, Tag 0DUP, proof).
- Prove that for a finite locally free groupoid in affine schemes $(U, R, s, t, c)$ with $U = \operatorname{Spec}(A)$, formation of the invariant subring $A^R$ commutes with flat base change of $A^R$ (The Stacks project authors, 2026, Tag 0DUP, proof).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUP](https://stacks.math.columbia.edu/tag/0DUP)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, definition of a universal homeomorphism ([Tag 0CI7](https://stacks.math.columbia.edu/tag/0CI7)).
