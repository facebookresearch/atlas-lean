# Fibres of the Quot forgetful morphism

**Lemma.** Let $S$ be a scheme, let $f \colon X \to B$ be a finitely presented separated morphism of algebraic spaces over $S$, and let $\mathcal F$ be a quasi-coherent $\mathcal O_X$-module. Let $\Phi \colon \mathit{Quot}_{\mathcal F/X/B} \to \mathcal C oh_{X/B}$ be the forgetful $1$-morphism of [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md) on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ for [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md).

Fix an $S$-scheme $T$ and an object $(h,\mathcal G)$ of $\mathcal C oh_{X/B}(T)$, where $h \colon T \to B$ and $\mathcal G$ is a quasi-coherent $\mathcal O_{X_T}$-module of [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md) on $X_T = X \times_{B,h} T$, flat over $T$, with scheme-theoretic support proper over $T$. Let

$$
\xi \colon (\mathrm{Sch}/T)_{\mathrm{fppf}} \longrightarrow \mathcal C oh_{X/B}
$$

be the corresponding $1$-morphism. Then the [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)

$$
\mathcal Z =
(\mathrm{Sch}/T)_{\mathrm{fppf}}
\times_{\xi,\mathcal C oh_{X/B},\Phi}
\mathit{Quot}_{\mathcal F/X/B}
$$

is a stack in setoids, and its corresponding sheaf of sets on $\mathrm{Sch}/T$ assigns to $T' \to T$ the set of surjections $u \colon \mathcal F_{T'} \twoheadrightarrow \mathcal G_{T'}$ of quasi-coherent $\mathcal O_{X_{T'}}$-modules on $X_{T'} = X_T \times_T T'$, where $\mathcal F_{T'}$ and $\mathcal G_{T'}$ are the pullbacks of $\mathcal F$ and $\mathcal G$.

## Depends on

- [Definition of the Quot functor](definition-of-the-quot-functor.md)
- [Associated category in setoids of the Quot functor](associated-category-in-setoids-of-the-quot-functor.md)
- [Fpqc sheaf property of the Quot functor](fpqc-sheaf-property-of-the-quot-functor.md)
- [Forgetful morphism from Quot to coherent sheaves](forgetful-morphism-from-quot-to-coherent-sheaves.md)
- [Algebraicity of the stack of coherent sheaves](algebraicity-of-the-stack-of-coherent-sheaves.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- [The fppf topology on schemes](../../grothendieck-topologies/fppf-topology-on-schemes.md)
- [Stack In Groupoids](../../not-yet-classified/fppf-stacks/stack-in-groupoids.md)
- [Finite presentation of a module](../../../RingTheory/modules/nakayama-and-finite-modules/finite-presentation.md)

## Proof depends on

- [Fpqc sheaf property of the Quot functor](fpqc-sheaf-property-of-the-quot-functor.md)
- [Two-fiber products of stacks in groupoids](../fibered-categories-and-stacks/two-fiber-products-of-stacks-in-groupoids.md)
- The Stacks Project, Algebraic Stacks, Section Tag 04SU, construction of the stack associated to a sheaf of sets.
- The Stacks Project, Stacks, Lemma Tag 05UI.
- The Stacks Project, Stacks, Lemma Tag 0430.

## Expansion

State the sheaf-to-stack construction from Section Tag 04SU. State and prove Lemma Tag 05UI and Lemma Tag 0430 with the hypotheses used for this $2$-fibre product.

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section [Tag 09TQ](https://stacks.math.columbia.edu/tag/09TQ), proof of Proposition [Tag 09TU](https://stacks.math.columbia.edu/tag/09TU), description of the $2$-fibre product $\mathcal Z$ and its associated sheaf.
