# Smooth groupoid presentation of an algebraic stack

Every surjective smooth morphism $f \colon \mathcal{S}_U \to \mathcal{X}$ from an algebraic space $U$ to an algebraic stack $\mathcal{X}$ over $S$ determines a smooth groupoid $(U, R = U \times_{\mathcal{X}} U, s, t, c)$ in algebraic spaces such that the canonical morphism $[U/R] \to \mathcal{X}$ is an equivalence of stacks.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$, let $\mathcal{X}$ be an algebraic stack over $S$, and let $f \colon \mathcal{S}_U \to \mathcal{X}$ be a surjective smooth $1$-morphism from an algebraic space $U$ over $S$. Form the $2$-fiber product $R = U \times_{f, \mathcal{X}, f} U$, which is an algebraic space over $S$ because $\Delta_{\mathcal{X}}$ is representable by algebraic spaces.

**Theorem (Smooth groupoid presentation).**

1. The two projections $s, t \colon R \to U$ are smooth morphisms of algebraic spaces, and composition of $2$-isomorphisms in $\mathcal{X}$ equips $(U, R, s, t, c)$ with the structure of a smooth groupoid in algebraic spaces over $S$.
2. The canonical $1$-morphism $f_{\mathrm{can}} \colon [U/R] \to \mathcal{X}$ induced by the $2$-coequalizer property of the quotient stack is an equivalence of algebraic stacks over $S$.

Such a datum $((U, R, s, t, c), [U/R] \xrightarrow{\sim} \mathcal{X})$ is a **presentation** of $\mathcal{X}$. When $\mathcal{X}$ is a Deligne–Mumford stack and $f \colon \mathcal{S}_U \to \mathcal{X}$ is chosen surjective and étale with $U$ a scheme, $(U, R, s, t, c)$ is an étale groupoid in algebraic spaces (and in schemes if $\Delta_{\mathcal{X}}$ is representable by schemes).

## Depends on

- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Is Artin Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack.md)
- [Smooth Atlas](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/smooth-atlas.md)

## Proof depends on

- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Equivalence criteria for categories fibered in groupoids and stacks](../fibered-categories-and-stacks/equivalence-criteria-for-stacks-in-groupoids.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 04T5](https://stacks.math.columbia.edu/tag/04T5)) and Definition ([Tag 04TI](https://stacks.math.columbia.edu/tag/04TI)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Proposition 4.3.1.
