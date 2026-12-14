# Definition of the Quot functor

**Definition.** Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented morphism of [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)s over $S$, and let $\mathcal F$ be a quasi-coherent $\mathcal O_X$-module. For a scheme $T$ with a morphism $h \colon T \to B$, put $X_T = X \times_{B,h} T$ and let $\mathcal F_T$ be the pullback of $\mathcal F$ to $X_T$.

The functor

$$
\mathrm{Quot}_{\mathcal F/X/B} \colon (\mathrm{Sch}/B)^{\mathrm{op}} \longrightarrow \mathrm{Set}
$$

assigns to $T$ the set of quotients $\mathcal F_T \twoheadrightarrow \mathcal Q$ (identified when they have the same kernel, as in Situation Tag 082O), where $\mathcal Q$ is a quasi-coherent $\mathcal O_{X_T}$-module of [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md), flat over $T$, with scheme-theoretic support proper over $T$. Pullback of quotients defines the maps of this functor.

Viewed as a functor on $(\mathrm{Sch}/S)^{\mathrm{op}}$, its elements over $T$ are pairs $(h,\mathcal Q)$ consisting of a morphism $h \colon T \to B$ and such a quotient $\mathcal F_T \twoheadrightarrow \mathcal Q$ on $X \times_{B,h} T$, endowed with the morphism to $B$ sending $(h,\mathcal Q)$ to $h$.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](../algebraic-spaces/algebraic-space-fppf-sheaf-definition.md)
- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Proof depends on

None; this is a definition.

## Expansion

State the compatibility of proper support with base change used to define pullback of quotients, from Derived Categories of Spaces, Lemma Tag 0CZJ, and flatness under base change from Morphisms of Spaces, Lemma Tag 081N.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section [Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ), Situation [Tag 09TR](https://stacks.math.columbia.edu/tag/09TR), equation [Tag 09TS](https://stacks.math.columbia.edu/tag/09TS), and the paragraph following Situation Tag 09TR; Section [Tag 082M](https://stacks.math.columbia.edu/tag/082M), Situation [Tag 082O](https://stacks.math.columbia.edu/tag/082O) (identification of quotients with the same kernel).
