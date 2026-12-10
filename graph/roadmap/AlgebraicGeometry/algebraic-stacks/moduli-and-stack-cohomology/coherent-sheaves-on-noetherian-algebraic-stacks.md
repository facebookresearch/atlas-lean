# Coherent sheaves on locally Noetherian algebraic stacks

On a locally Noetherian algebraic stack $\mathcal{X}$, an $\mathcal{O}_{\mathcal{X}}$-module is coherent if and only if it is quasi-coherent of finite type, equivalently of finite presentation, equivalently coherent on a smooth atlas, and $\mathrm{Coh}(\mathcal{O}_{\mathcal{X}})$ is an abelian Serre subcategory of $\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$.

Let $\mathcal{X}$ be a locally Noetherian algebraic stack over a base scheme $S$ (meaning there exists a smooth surjective atlas $U \to \mathcal{X}$ from a locally Noetherian scheme $U$).

**Lemma (Coherent sheaves on locally Noetherian stacks).**

**Characterizations of coherence (`Tag 0GR5`).** For an $\mathcal{O}_{\mathcal{X}}$-module $\mathcal{F}$, the following conditions are equivalent: (a) $\mathcal{F}$ is a quasi-coherent $\mathcal{O}_{\mathcal{X}}$-module of finite type (the definition of coherence on a locally Noetherian algebraic stack); (b) $\mathcal{F}$ is an $\mathcal{O}_{\mathcal{X}}$-module of finite presentation; (c) $\mathcal{F}$ is quasi-coherent and for every morphism $f \colon U \to \mathcal{X}$ from a locally Noetherian algebraic space $U$, the pullback $f^* \mathcal{F}|_{U_{\mathrm{et}}}$ is coherent; and (d) $\mathcal{F}$ is quasi-coherent and for some surjective smooth morphism $f \colon U \to \mathcal{X}$ from a locally Noetherian algebraic space $U$, $f^* \mathcal{F}|_{U_{\mathrm{et}}}$ is coherent.

**Abelian Serre subcategory (`Tag 0GR9`, `Tag 0GRB`).** The category $\mathrm{Coh}(\mathcal{O}_{\mathcal{X}})$ of coherent $\mathcal{O}_{\mathcal{X}}$-modules is abelian (with cokernels and images agreeing with those in $\mathrm{Mod}(\mathcal{O}_{\mathcal{X}})$, `Tag 0GR9`) and forms a Serre subcategory of $\mathrm{QCoh}(\mathcal{O}_{\mathcal{X}})$ (`Tag 0GRB`).

## Depends on

- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Abelian structure, flat pullback, and higher direct images of quasi-coherent sheaves on stacks](abelian-structure-and-flat-pullback-of-qcoh-on-stacks.md)
- [Smooth-local properties of algebraic stacks](../artin-and-deligne-mumford-stacks/properties-of-algebraic-stacks-smooth-local.md)

## Proof depends on

- [Quasi-coherent sheaves on algebraic stacks and lisse-étale equivalence](quasi-coherent-sheaves-on-algebraic-stacks.md)
- [Abelian structure, flat pullback, and higher direct images of quasi-coherent sheaves on stacks](abelian-structure-and-flat-pullback-of-qcoh-on-stacks.md)
- [Fpqc descent of finiteness and flatness of quasi-coherent sheaves](../flat-descent/fpqc-descent-of-quasi-coherent-module-properties.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0GR5](https://stacks.math.columbia.edu/tag/0GR5)), Lemma ([Tag 0GR9](https://stacks.math.columbia.edu/tag/0GR9)), and Lemma ([Tag 0GRB](https://stacks.math.columbia.edu/tag/0GRB)).
- G. Laumon and L. Moret-Bailly, [*Champs algébriques*](https://doi.org/10.1007/978-3-540-24899-6), Ergebnisse der Math. 39, Springer, 2000, Ch. 15.
