# Compact Ind reconstruction for spectral local systems

For any U-small Kan complex S and A_S=(Fun(S,Sp_U))^omega with the U-small compact skeleton A_S, restricted Yoneda and the compact inclusion induce an equivalence Ind(A_S)≃Fun(S,Sp_U). In particular every X is the filtered colimit of the compact-source diagram A_S/X→C_S. A_S is already idempotent complete; no equality of a raw non-idempotent category with the compact objects of its Ind-completion is asserted.

## Proof sketch

NS I.4.1(i) makes C_S compactly generated. Finite colimits, stable shifts and retracts of the point-induced compact spheres form the compact stable subcategory. Its filtered Ind-completion has compact generators, and the inclusion extends continuously to C_S. Mapping-space comparison is first checked on compact sources using compactness, then on their filtered colimits using limits in the source variable; the compact generator condition gives essential surjectivity. The category-of-elements presentation of the restricted Yoneda presheaf is A_S/X. The compact Ind criterion and stable Ind reconstruction apply to this small idempotent-complete subcategory. The U-small finite-colimit/retract closure of the generators supplies the small domain; its objectwise U-valued mapping-space presheaves make every compact-source overcategory essentially U-small.

## Depends on

- [Stability and presentability of spectral local systems](spectral-local-systems-stable-presentable.md)
- [The compact-source overcategory](compact-source-overcategory.md)
- [Ind-completion of a small infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/ind-completion.md)

## Proof depends on

- [Point-induced spheres detect and generate local systems](point-induced-spheres-detect-and-generate.md)
- [Point induction preserves compact spectra](point-induction-preserves-compact-spectra.md)
- [Ind from compact generators](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-compact-generation-equivalence.md)
- [Stable Ind-completion recovers compact objects](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/stable-ind-compact-reconstruction.md)
- [The filtered Ind universal property](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-filtered-colimit-universal-property.md)
- [The compact-source overcategory is filtered](compact-source-overcategory-is-filtered.md)

## Expansion

1. Identify the compact subcategory as the essentially small finite-colimit
   and retract closure of the shifted point-induced spheres.
2. Prove the mapping-space comparison for the filtered extension, first
   from compact sources and then from filtered colimits of those sources.
3. Use generation for essential surjectivity and identify the resulting
   presentation of an object with its compact-source category of elements.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(i), proof and the compact-restriction step of (iii), author pp. 28–29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Propositions 5.3.5.10–11, pp. 402–404; Proposition 5.5.1.9, pp. 457–458; Lemma 5.4.2.4 and proof, pp. 420–421; Proposition 5.4.2.17, pp. 423–424; Proposition 5.5.7.8, pp. 499–500, compact-object/Ind correspondence; Proposition 5.3.4.17, pp. 398–399, finite-colimit and retract compactness proof.
