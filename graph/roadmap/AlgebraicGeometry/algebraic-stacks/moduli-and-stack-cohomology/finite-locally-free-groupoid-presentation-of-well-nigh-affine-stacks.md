# Finite locally free groupoid presentation of well-nigh affine stacks

**Lemma.** Let $\mathcal{X}$ be an algebraic stack. The following conditions are equivalent:

1. $\mathcal{X}$ is [well-nigh affine](well-nigh-affine-algebraic-stacks.md).
2. There exists a groupoid scheme $(U,R,s,t,c)$, with affine schemes $U$ and $R$, source and target maps $s,t \colon R \to U$ finite locally free, and composition $c$, such that $\mathcal{X}$ is the associated [quotient stack](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md) $[U/R]$.

If these conditions hold, $\mathcal{X}$ is quasi-compact, quasi-Deligne–Mumford, and separated. Here quasi-Deligne–Mumford means that the absolute diagonal of $\mathcal{X}$ over $\operatorname{Spec}\mathbb Z$ is locally quasi-finite.

## Depends on

- [Well-nigh affine algebraic stacks](well-nigh-affine-algebraic-stacks.md)
- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)

## Proof depends on

- Tag 0DUM: the equivalence of the two presentations and the quasi-compactness, quasi-Deligne–Mumford property, and separatedness.

## Expansion

Establish both directions of the groupoid characterization and the quasi-compactness, quasi-Deligne–Mumford property, and separatedness of the stack.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section 106.13, Lemma ([Tag 0DUM](https://stacks.math.columbia.edu/tag/0DUM)).
- The Stacks Project (commit `a04446e57ec1`), Morphisms of Stacks, definitions of a quasi-DM morphism (diagonal locally quasi-finite) and a quasi-DM stack (quasi-DM over $\operatorname{Spec}\mathbb Z$).
