# Generalized Tate cohomology as a compact-source colimit

Let p:S→* and p_*X=lim_S X for a U-small Kan complex S. The canonical generalized Tate functor T_S of NS I.4.1(ii) has the natural formula T_S(X)≃colim_(c→X in A_S/X) p_* cofib(c→X). Its natural map p_*X→T_S(X) is induced by the arrows X→cofib(c→X). In particular T_S(c)=0 for compact c. The formula uses the essentially U-small compact-source slice A_S/X, so it is a U-small colimit in Sp_U.

## Proof sketch

Apply the exact-functor Verdier localization in NS I.3.3(iii) to the stable compact subcategory of C_S and to the exact cohomology functor p_*. Its localization sends the compact-source arrow c→X to cofib(c→X), giving the displayed filtered colimit. If X is compact, id_X is a final object of A_S/X and its cofiber is zero. This is the exact formula in the published I.4.1(ii) proof; it is not an assertion that the same localization has a universal property among all arbitrary nonexact functors. The category C_S is generally U-large, so do not apply the small-category theorem I.3.3 directly to C_S with target Sp_U in universe V. For any finite coherent input diagram in C_S, take the essentially U-small stable full subcategory B generated under finite limits/colimits, shifts and equivalences by the U-small A_S together with these finitely many inputs. Its smallness follows from local U-smallness and the same finite-closure construction used for A_S. Apply I.3.3(iii) in universe U to the stable pair A_S⊂B and the restricted exact functor p_*|B:B→Sp_U. For X in B, the resulting indexing category is exactly A_S/X, so its formula agrees with the global displayed formula. Enlargement to a larger such B gives the same formula by the full localization/Kan universal property; compatible restrictions therefore assemble the canonical transformation and its exactness on every finite diagram. The actual coherent assembly of these small restrictions is retained as a construction frontier; neither Sp_U nor p_* is assumed to preserve V-small colimits.

## Depends on

- [Pushforward of a parametrized spectrum](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [The compact-source overcategory](compact-source-overcategory.md)
- [Colimit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [The compact-source overcategory is filtered](compact-source-overcategory-is-filtered.md)
- [Compact Ind reconstruction for spectral local systems](spectral-local-system-compact-ind-reconstruction.md)
- [Exact functors between stable ∞-categories](../../../../../../CategoryTheory/higher-categories/stable-infinity-categories/exact-functor-characterization.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Construct the exact-functor Verdier localization on the U-small stable closure of the compact category and each finite input diagram, and prove coherent compatibility under enlarging this closure.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(ii), proof and displayed compact-source colimit, author p28; Theorem I.3.3(iii), exact-functor Verdier localization proof, author pp20–23.
