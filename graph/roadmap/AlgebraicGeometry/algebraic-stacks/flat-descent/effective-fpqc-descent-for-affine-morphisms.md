# Effective fpqc descent for affine morphisms

Every descent datum of affine morphisms $(V_i \to X_i, \varphi_{ij})$ relative to an fpqc covering $\{X_i \to S\}_{i \in I}$ of a scheme $S$ is effective, and the descended morphism $V \to S$ is affine.

Let $S$ be a scheme and let $\{X_i \to S\}_{i \in I}$ be an fpqc covering. Let $(V_i / X_i, \varphi_{ij})$ be a descent datum of schemes relative to $\{X_i \to S\}$: each $V_i \to X_i$ is a morphism of schemes and $\varphi_{ij} \colon V_i \times_S X_j \to X_i \times_S V_j$ are isomorphisms over $X_i \times_S X_j$ satisfying the cocycle condition on triple fiber products.

**Theorem (Effective fpqc descent for affine morphisms).** If every morphism $\pi_i \colon V_i \to X_i$ is affine, then the descent datum $(V_i / X_i, \varphi_{ij})$ is effective: there exists a scheme $V$ with a morphism $\pi \colon V \to S$ (necessarily affine by fpqc descent of affineness) whose canonical descent datum is isomorphic to $(V_i / X_i, \varphi_{ij})$.

Because the pullback functor from $S$-schemes to descent data along an fpqc covering is fully faithful (`Tag 023Q`), the descended morphism $V \to S$ is unique up to canonical isomorphism compatible with the descent datum. In the affine reduction $\operatorname{Spec}(A) \to \operatorname{Spec}(R)$, the descent datum on $V = \operatorname{Spec}(B)$ induces an $A$-algebra descent datum on $B$, descending via faithfully flat descent for modules to an $R$-algebra $B_0$ with $V_0 = \operatorname{Spec}(B_0) \to \operatorname{Spec}(R)$.

## Depends on

- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Fpqc descent of affine and quasi-affine morphism properties](fpqc-descent-of-affine-and-quasi-affine-properties.md)
- [Descent Action](../../schemes-and-morphisms/flat-morphisms-and-descent/descent-action/descent-action.md)
- [Effective](../../schemes-and-morphisms/flat-morphisms-and-descent/descent-action/effective.md)

## Proof depends on

- [Faithfully flat descent for modules](faithfully-flat-descent-for-modules.md)
- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Fpqc descent of affine and quasi-affine morphism properties](fpqc-descent-of-affine-and-quasi-affine-properties.md)
- [Faithfully flat descent for algebras](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/bijective-tensor-product-equalizer-of-fa.md)
- [Effective of finite Locally Free](../../schemes-and-morphisms/flat-morphisms-and-descent/descent-action/effective-of-finite-locally-free.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0245](https://stacks.math.columbia.edu/tag/0245)), Definition ([Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)), and Lemma ([Tag 023Q](https://stacks.math.columbia.edu/tag/023Q)).
- A. Vistoli, *Grothendieck topologies, fibered categories and descent theory*, in *Fundamental Algebraic Geometry*, Math. Surveys Monogr. 123, AMS, 2005, Theorem 4.33, pp. 90–91.
- A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Lecture Notes in Math. 224, Springer, 1971, Exposé VIII, Corollary 2.2.
