# Inertia stack and relative inertia of an algebraic stack

The inertia stack $\mathcal{I}_{\mathcal{X}}$ of an algebraic stack $\mathcal{X}$ is an algebraic stack whose projection $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ is representable by algebraic spaces, locally of finite type, and pulls back along $x \colon T \to \mathcal{X}$ to $\underline{\mathrm{Aut}}_{\mathcal{X}}(x)$.

Let $\mathcal{X}$ be an algebraic stack over $S$, and more generally let $f \colon \mathcal{X} \to \mathcal{Y}$ be a $1$-morphism of algebraic stacks over $S$. The **inertia stack** $\mathcal{I}_{\mathcal{X}}$ has fiber over a scheme $T$ consisting of pairs $(x, \alpha)$ with $x \in \operatorname{Ob}(\mathcal{X}_T)$ and $\alpha \in \operatorname{Aut}_{\mathcal{X}_T}(x)$; the **relative inertia stack** $\mathcal{I}_{\mathcal{X}/\mathcal{Y}}$ consists of pairs $(x, \alpha)$ such that $f(\alpha) = \mathrm{id}_{f(x)}$.

**Theorem (Algebraicity and representability of inertia).**

**2-fiber product realization.** There are canonical equivalences of stacks in groupoids

$$\mathcal{I}_{\mathcal{X}} \simeq \mathcal{X} \times_{\Delta, \mathcal{X} \times_S \mathcal{X}, \Delta} \mathcal{X}, \qquad \mathcal{I}_{\mathcal{X}/\mathcal{Y}} \simeq \mathcal{X} \times_{\Delta_f, \mathcal{X} \times_{\mathcal{Y}} \mathcal{X}, \Delta_f} \mathcal{X}.$$

**Algebraicity and local finite type.** Both $\mathcal{I}_{\mathcal{X}}$ and $\mathcal{I}_{\mathcal{X}/\mathcal{Y}}$ are algebraic stacks, and the canonical projections $\mathcal{I}_{\mathcal{X}} \to \mathcal{X}$ and $\mathcal{I}_{\mathcal{X}/\mathcal{Y}} \to \mathcal{X}$ are representable by algebraic spaces and locally of finite type.

**Pullback to automorphism group spaces.** For every scheme $T$ and object $x \in \operatorname{Ob}(\mathcal{X}_T)$, the $2$-fiber product $T \times_{x, \mathcal{X}} \mathcal{I}_{\mathcal{X}}$ is canonically isomorphic to the automorphism group algebraic space $\underline{\mathrm{Aut}}_{\mathcal{X}}(x)$ over $T$.

## Depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Isom Presheaf](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/isom-presheaf.md)

## Proof depends on

- [Two-fiber products of algebraic stacks and lifting morphisms to presentations](two-fiber-products-of-algebraic-stacks.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Compatibility of stackification with 2-fiber products and inertia](../fibered-categories-and-stacks/stackification-commutes-with-two-fiber-products-and-inertia.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 050Q](https://stacks.math.columbia.edu/tag/050Q)), Section ([Tag 050P](https://stacks.math.columbia.edu/tag/050P)), and Lemma ([Tag 042I](https://stacks.math.columbia.edu/tag/042I)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §8.1.17.
