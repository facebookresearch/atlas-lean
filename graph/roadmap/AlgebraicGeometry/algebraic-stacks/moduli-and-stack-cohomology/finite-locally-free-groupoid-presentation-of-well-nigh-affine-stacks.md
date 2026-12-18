# Finite locally free groupoid presentation of well-nigh affine stacks

An [algebraic stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md) $\mathcal{X}$ is [well-nigh affine](well-nigh-affine-algebraic-stacks.md) if and only if it can be presented as the [quotient stack](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md) $[U/R]$ of a groupoid scheme $(U,R,s,t,c)$ whose object and morphism schemes $U$ and $R$ are affine and whose source and target projections $s,t \colon R \to U$ are finite locally free. Any algebraic stack satisfying these equivalent conditions is separated, quasi-compact, and quasi-Deligne–Mumford (its absolute diagonal over $\operatorname{Spec}\mathbb Z$ is locally quasi-finite).

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Is Artin Stack](../../not-yet-classified/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)

## Expansion

- Prove that if $U \to \mathcal{X}$ is a surjective, flat, finite and finitely presented morphism from an affine scheme $U$ to an algebraic stack $\mathcal{X}$, then the [2-fiber product](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md) $R = U \times_{\mathcal{X}} U$ is an affine scheme with finite locally free projections $s, t \colon R \to U$ (The Stacks project authors, 2026, Tag 0DUM, proof).

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUM](https://stacks.math.columbia.edu/tag/0DUM)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, Definition 101.4.1 ([Tag 04YW](https://stacks.math.columbia.edu/tag/04YW)) and Definition 101.4.2 ([Tag 050D](https://stacks.math.columbia.edu/tag/050D)): a quasi-DM morphism has locally quasi-finite diagonal, and a quasi-DM stack is quasi-DM over $\operatorname{Spec}\mathbb Z$.
