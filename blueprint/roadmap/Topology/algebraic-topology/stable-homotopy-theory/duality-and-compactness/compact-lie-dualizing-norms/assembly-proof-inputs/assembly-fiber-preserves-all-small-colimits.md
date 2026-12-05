# The assembly fiber preserves all small colimits

For every U-small Kan complex S, the functor A_S^asm:C_S→Sp_U preserves all U-small colimits. On compact c it is canonically p_*c. No assertion that p_* itself preserves all colimits is made.

## Proof sketch

For a filtered diagram X_j, use the equivalence A_S/(colim_j X_j)≃colim_j A_S/X_j and the source's Fubini comparison for colimits to commute the two compact-source colimits. Thus A_S^asm preserves filtered colimits. The Tate localization and p_* are exact, hence their fiber is exact and preserves finite colimits. The compact Ind reconstruction and HTT 5.5.1.9 then imply preservation of every small colimit; this is the additional hypothesis behind NS's reduction to filtered colimits. For compact c the final id_c term in the fiber colimit is p_*c.

## Depends on

- [The assembly fiber as a compact-source cohomology colimit](assembly-fiber-compact-source-colimit.md)
- [Stability and presentability of spectral local systems](spectral-local-systems-stable-presentable.md)

## Proof depends on

- [Compact-source slices commute with filtered colimits](compact-source-overcategory-filtered-colimit.md)
- [Exact compact restriction determines colimit-preserving functors](exact-compact-restriction-colimit-extension.md)
- [Spectral colimits commute with finite exact limits](../../../../../../CategoryTheory/higher-categories/hermitian-k-theory/stable-completions/spectral-colimits-finite-exactness.md)
- [Generalized Tate cohomology as a compact-source colimit](generalized-tate-compact-source-colimit.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Construct the compact-source cofinal/Fubini comparison and the exact localization, then apply the compact Ind and finite-colimit preservation criterion.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iii), full filtered-colimit calculation, author pp28–29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Propositions 4.2.3.8 and Corollary 4.2.3.10; Proposition 5.5.1.9, pp457–458.
