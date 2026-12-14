# Representability of the Quot forgetful morphism

**Proposition.** Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented separated morphism of algebraic spaces over $S$, and let $\mathcal F$ be a quasi-coherent $\mathcal O_X$-module. The forgetful $1$-morphism

$$
\Phi \colon \mathit{Quot}_{\mathcal F/X/B} \longrightarrow \mathcal C oh_{X/B}
$$

of [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md) is representable by algebraic spaces.

More precisely, fix an $S$-scheme $T$ and an object $(h,\mathcal G)$ of $\mathcal C oh_{X/B}(T)$, with $h \colon T \to B$ and $\mathcal G$ a quasi-coherent $\mathcal O_{X_T}$-module of [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md) on $X_T = X \times_{B,h} T$, flat over $T$, with scheme-theoretic support proper over $T$. Write $\mathcal F_T$ for the pullback of $\mathcal F$. The [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md) $\mathcal Z$ of $\Phi$ over $(h,\mathcal G)$ is representable by an open subspace of the algebraic space $\mathit{Hom}(\mathcal F_T,\mathcal G)$ representing the functor $T' \mapsto \operatorname{Hom}_{\mathcal O_{X_{T'}}}(\mathcal F_{T'},\mathcal G_{T'})$ on $\mathrm{Sch}/T$, namely the open subfunctor of surjections $\mathcal F_{T'} \twoheadrightarrow \mathcal G_{T'}$.

## Depends on

- [Definition of the Quot functor](definition-of-the-quot-functor.md)
- [Associated category in setoids of the Quot functor](associated-category-in-setoids-of-the-quot-functor.md)
- [Forgetful morphism from Quot to coherent sheaves](forgetful-morphism-from-quot-to-coherent-sheaves.md)
- [Fibres of the Quot forgetful morphism](fibres-of-the-quot-forgetful-morphism.md)
- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Proof depends on

- [Fibres of the Quot forgetful morphism](fibres-of-the-quot-forgetful-morphism.md)
- The Stacks Project, Proposition Tag 08K6, representability of the Hom functor invoked in the proof of Proposition Tag 09TU.
- The Stacks Project, Flatness on Spaces, Lemma Tag 09TP, openness of surjectivity.

## Expansion

State the complete hypotheses and conclusion of Proposition Tag 08K6 and account for all results used in its proof. State and prove Lemma Tag 09TP with its exact hypotheses. Account for the stack and sheaf identifications used in the description of the fibres of $\Phi$.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section [Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ), proof of Proposition [Tag 09TU](https://stacks.math.columbia.edu/tag/09TU), final paragraph; Proposition [Tag 08K6](https://stacks.math.columbia.edu/tag/08K6); and Flatness on Spaces, Lemma [Tag 09TP](https://stacks.math.columbia.edu/tag/09TP).
