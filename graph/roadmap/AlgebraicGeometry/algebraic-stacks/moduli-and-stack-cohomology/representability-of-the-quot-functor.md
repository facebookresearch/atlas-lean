# Representability of the Quot functor by an algebraic space

For a separated finitely presented morphism $f \colon X \to B$ of algebraic spaces and a quasi-coherent $\mathcal{O}_X$-module $\mathcal{F}$, Grothendieck's Quot functor $\mathrm{Quot}_{\mathcal{F}/X/B}$ is representable by an algebraic space, which is locally of finite presentation over $B$ whenever $\mathcal{F}$ is of finite presentation.

Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented morphism of algebraic spaces over $S$, and let $\mathcal{F}$ be a quasi-coherent $\mathcal{O}_X$-module. The **Quot functor** (`Tag 09TR`, Section `Tag 09TQ`)

$$\mathrm{Quot}_{\mathcal{F}/X/B} \colon (\mathrm{Sch}/B)_{\mathrm{fppf}}^{\mathrm{op}} \longrightarrow \mathrm{Set}$$

assigns to a $B$-scheme $T \to B$ the set of isomorphism classes of surjective $\mathcal{O}_{X_T}$-module homomorphisms $\mathcal{F}_T \twoheadrightarrow \mathcal{Q}$ where $\mathcal{Q}$ is of finite presentation over $\mathcal{O}_{X_T}$, flat over $T$, and has scheme-theoretic support proper over $T$.

**Theorem (Artin, Olsson–Starr, Stacks Project).** If $f \colon X \to B$ is of finite presentation and separated, then $\mathrm{Quot}_{\mathcal{F}/X/B}$ is an algebraic space (`Tag 09TU`). If in addition $\mathcal{F}$ is of finite presentation, then $\mathrm{Quot}_{\mathcal{F}/X/B} \to B$ is locally of finite presentation (`Tag 09TU`).

## Expansion

Complete the dependency accounting in the supporting pages: the sheaf property of the finitely presented quotient functor (Tag 082P), descent of properness (Tag 0422), compatibility of scheme-theoretic support with flat base change (Tag 089C), and extension of quotient data to algebraic spaces (Tag 0D3U). Account also for compatibility of proper support with base change (Tag 0CZJ).

State the associated-stack construction from Algebraic Stacks, Section Tag 04SU, and the setoid and sheaf identifications in Stacks, Lemmas Tag 05UI and Tag 0430. State the complete Hom-representability result and proof in Proposition Tag 08K6, and state and prove openness of surjectivity in Lemma Tag 09TP.

State and prove Algebraic Stacks, Lemma Tag 05UM, and account for the passage to an algebraic space using Theorem Tag 09DS and Proposition Tag 04SZ. Supply the argument for the local-finite-presentation conclusion of Proposition Tag 09TU when $\mathcal F$ is finitely presented, specifying the finite-presentation results used; do not infer a finite-presentation statement for Hom from hypotheses alone.

## Depends on

- [Definition of the Quot functor](definition-of-the-quot-functor.md)
- [Associated category in setoids of the Quot functor](associated-category-in-setoids-of-the-quot-functor.md)
- [Fpqc sheaf property of the Quot functor](fpqc-sheaf-property-of-the-quot-functor.md)
- [Quotient data over algebraic-space test objects](quotient-data-over-algebraic-space-test-objects.md)
- [Forgetful morphism from Quot to coherent sheaves](forgetful-morphism-from-quot-to-coherent-sheaves.md)
- [Fibres of the Quot forgetful morphism](fibres-of-the-quot-forgetful-morphism.md)
- [Representability of the Quot forgetful morphism](representability-of-the-quot-forgetful-morphism.md)
- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Algebraic stacks with trivial inertia are algebraic spaces](../artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)

## Proof depends on

- [Fpqc sheaf property of the Quot functor](fpqc-sheaf-property-of-the-quot-functor.md)
- [Fibres of the Quot forgetful morphism](fibres-of-the-quot-forgetful-morphism.md)
- [Representability of the Quot forgetful morphism](representability-of-the-quot-forgetful-morphism.md)
- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Algebraic stacks with trivial inertia are algebraic spaces](../artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)
- The Stacks Project, Algebraic Stacks, Section Tag 04SU.
- The Stacks Project, Algebraic Stacks, Lemma Tag 05UM.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ)), Situation ([Tag 09TR](https://stacks.math.columbia.edu/tag/09TR)), Lemma ([Tag 09TT](https://stacks.math.columbia.edu/tag/09TT)), Proposition ([Tag 09TU](https://stacks.math.columbia.edu/tag/09TU)), Proposition ([Tag 08K6](https://stacks.math.columbia.edu/tag/08K6)), Theorem ([Tag 09DS](https://stacks.math.columbia.edu/tag/09DS)), Proposition ([Tag 04SZ](https://stacks.math.columbia.edu/tag/04SZ)), and Remark ([Tag 0CZW](https://stacks.math.columbia.edu/tag/0CZW)).
- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of K. Kodaira)*, Univ. Tokyo Press, 1969, Theorem 6.1, pp. 58–65.
- M. Olsson and J. Starr, [*Quot functors for Deligne–Mumford stacks*](https://doi.org/10.1081/AGB-120022454), Comm. Algebra 31 (2003), no. 8, 4069–4096.
