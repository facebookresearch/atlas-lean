# Representability of the Quot functor by an algebraic space

For a separated finitely presented morphism $f \colon X \to B$ of algebraic spaces and a quasi-coherent $\mathcal{O}_X$-module $\mathcal{F}$, Grothendieck's Quot functor $\mathrm{Quot}_{\mathcal{F}/X/B}$ is representable by an algebraic space, which is locally of finite presentation over $B$ whenever $\mathcal{F}$ is of finite presentation.

Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented morphism of algebraic spaces over $S$, and let $\mathcal{F}$ be a quasi-coherent $\mathcal{O}_X$-module. The **Quot functor** (`Tag 09TR`, Section `Tag 09TQ`)

$$\mathrm{Quot}_{\mathcal{F}/X/B} \colon (\mathrm{Sch}/B)_{\mathrm{fppf}}^{\mathrm{op}} \longrightarrow \mathrm{Set}$$

assigns to a $B$-scheme $T \to B$ the set of isomorphism classes of surjective $\mathcal{O}_{X_T}$-module homomorphisms $\mathcal{F}_T \twoheadrightarrow \mathcal{Q}$ where $\mathcal{Q}$ is of finite presentation over $\mathcal{O}_{X_T}$, flat over $T$, and has scheme-theoretic support proper over $T$.

**Theorem (Artin, Olsson–Starr, Stacks Project).** If $f \colon X \to B$ is of finite presentation and separated, then $\mathrm{Quot}_{\mathcal{F}/X/B}$ is an algebraic space (`Tag 09TU`). If in addition $\mathcal{F}$ is of finite presentation, then $\mathrm{Quot}_{\mathcal{F}/X/B} \to B$ is locally of finite presentation (`Tag 09TU`).

## Expansion

- Prove that $\mathrm{Quot}_{\mathcal{F}/X/B}$ satisfies the sheaf property for the fpqc topology (The Stacks project authors, 2026, Tag 09TT, proof).
- Prove that an algebraic stack over $S$ is representable by an algebraic space if and only if it is a stack in setoids ([Algebraic stacks with trivial inertia are algebraic spaces](../artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)).
- Prove that for a separated finitely presented morphism $f \colon X \to B$ of algebraic spaces over $S$, the stack $\mathcal{C}oh_{X/B}$ is an algebraic stack over $S$ ([Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)).
- Prove that for a scheme $T$ over $S$ and an object $(h,\mathcal{G})$ of $\mathcal{C}oh_{X/B}$ over $T$, the $2$-fibre product of $(\mathrm{Sch}/T)_{\mathrm{fppf}}$ with the stack in groupoids of $\mathrm{Quot}_{\mathcal{F}/X/B}$ over $\mathcal{C}oh_{X/B}$ is a stack in setoids whose corresponding sheaf assigns to a scheme $T'$ over $T$ the set of surjections $\mathcal{F}_{T'} \to \mathcal{G}_{T'}$ of quasi-coherent $\mathcal{O}_{X_{T'}}$-modules (stated without proof in The Stacks project authors, 2026, Tag 09TU, proof).
- Prove that this sheaf is representable by an open subspace of the algebraic space $\mathit{Hom}(\mathcal{F}_T,\mathcal{G})$ of homomorphisms $\mathcal{F}_{T'}\to\mathcal{G}_{T'}$, given by Tag 08K6 (The Stacks project authors, 2026, Tag 09TU, proof).

Decompose into: (1) verification that $\mathrm{Quot}_{\mathcal{F}/X/B}$ satisfies the fpqc sheaf property (`Tag 09TT`); (2) construction of the forgetful $1$-morphism from the setoid stack associated to $\mathrm{Quot}_{\mathcal{F}/X/B}$ to $\mathcal{C}oh_{X/B}$ sending $[\mathcal{F}_T \twoheadrightarrow \mathcal{Q}]$ to $\mathcal{Q}$; (3) proof that this $1$-morphism is representable by algebraic spaces (open subfunctor of $\mathrm{Hom}(\mathcal{F}_T, \mathcal{Q})$ via `Tag 08K6` and openness of surjectivity); (4) deduction from algebraicity of $\mathcal{C}oh_{X/B}$ (`Tag 09DS`) and triviality of automorphisms of quotients (`Tag 04SZ`) that $\mathrm{Quot}_{\mathcal{F}/X/B}$ is an algebraic space, locally of finite presentation over $B$ when $\mathcal{F}$ is of finite presentation (`Tag 09TU`; compare also the direct Artin-axioms remark `Tag 0CZW`).

## Depends on

- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Algebraic stacks with trivial inertia are algebraic spaces](../artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)

## Proof depends on

- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Algebraic stacks with trivial inertia are algebraic spaces](../artin-and-deligne-mumford-stacks/algebraic-stacks-with-trivial-inertia-are-algebraic-spaces.md)
- [Artin's representability criterion for algebraic spaces](../algebraic-spaces/artin-representability-criterion-for-algebraic-spaces.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ)), Situation ([Tag 09TR](https://stacks.math.columbia.edu/tag/09TR)), Lemma ([Tag 09TT](https://stacks.math.columbia.edu/tag/09TT)), Proposition ([Tag 09TU](https://stacks.math.columbia.edu/tag/09TU)), Proposition ([Tag 08K6](https://stacks.math.columbia.edu/tag/08K6)), Theorem ([Tag 09DS](https://stacks.math.columbia.edu/tag/09DS)), Proposition ([Tag 04SZ](https://stacks.math.columbia.edu/tag/04SZ)), and Remark ([Tag 0CZW](https://stacks.math.columbia.edu/tag/0CZW)).
- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of K. Kodaira)*, Univ. Tokyo Press, 1969, Theorem 6.1, pp. 58–65.
- M. Olsson and J. Starr, [*Quot functors for Deligne–Mumford stacks*](https://doi.org/10.1081/AGB-120022454), Comm. Algebra 31 (2003), no. 8, 4069–4096.
