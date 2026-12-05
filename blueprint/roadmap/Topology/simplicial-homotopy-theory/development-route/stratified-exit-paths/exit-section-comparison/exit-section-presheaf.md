# The exit-path section presheaf

Let $X\to P$ be a paracompact Hausdorff poset-stratified space, and set $S_X=\operatorname{Sing}_P(X)$. Let $\mathcal A_X$ be the simplicial model category of simplicial sets over $S_X$ with the covariant model structure, and $\mathcal A_X^\circ$ its full simplicial subcategory of fibrant-cofibrant objects. The cofibrations are monomorphisms and the fibrant objects are the left fibrations to $S_X$.

The exit-path section presheaf functor is

$$\Psi_X:N_{\mathrm{hc}}(\mathcal A_X^\circ)\longrightarrow\operatorname{Fun}(N(\mathcal B(X))^{\mathrm{op}},\mathcal S),\qquad
\Psi_X(M)(U)=\operatorname{Map}_{/S_X}(\operatorname{Sing}_P(U),M).$$

Here $N_{\mathrm{hc}}$ is the homotopy-coherent nerve, and $N(\mathcal B(X))$ is the ordinary nerve. Use the simplicial enrichment of the slice, so a restriction is literal precomposition with the stratified singular map of the inclusion. The enriched functor of $U$ and $M$ has Kan-complex values by the section-space result. Taking its homotopy-coherent nerve and currying gives the displayed presheaf functor. This defines it before any sheaf descent assertion and without choosing a straightening equivalence or an identification with a sheaf model.

## Depends on

- [The open Fσ basis site](open-fsigma-basis-site.md)
- [Section spaces of a left fibration on exit-path simplices](exit-section-spaces.md)
- [Mapping Over Map](../../../../not-yet-classified/simplicial-covariant-models/mapping-over-map.md)
- [Nerve of a category](../../../nerve-of-category.md)

## Sources

- Jacob Lurie, [*Higher Algebra*](https://www.math.ias.edu/~lurie/papers/HA.pdf), September 2017, Notation A.9.1 and Construction A.9.2. The sheaf-value assertion is the subsequent Lemma A.9.5, not part of the definition.
- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), corrected 2012 edition, Definition 1.1.5.5 for the homotopy-coherent nerve, Propositions 2.1.4.7–2.1.4.8 for the simplicial model structure and Corollary 2.2.3.12 for the fibrant objects.
- Peter J. Haine, [*On the homotopy theory of stratified spaces*](https://doi.org/10.24033/asens.2576), Ann. Sci. ENS 57 (2024), 351–384, Recollection 1.2.6 and Remark 1.2.9, for the literal stratified singular objects and their relative maps. The displayed presheaf is obtained by applying the published covariant slice enrichment above to those objects and taking its nerve, without a descent or straightening step.
