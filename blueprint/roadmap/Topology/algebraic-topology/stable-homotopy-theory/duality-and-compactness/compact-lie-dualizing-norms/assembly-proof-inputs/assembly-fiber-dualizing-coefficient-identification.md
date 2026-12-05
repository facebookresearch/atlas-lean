# Identification of the assembly dualizing coefficient

Under the coefficient classification F_D(X)=p!(D smash X), the colimit-preserving assembly fiber A_S^asm corresponds to the local system D_S(s)=lim_(t in S) Sigma-infinity-plus Map_S(s,t). Therefore A_S^asm(X)≃p!(D_S smash X) naturally for every X. Transport in s is precomposition by inverse paths and transport in t is postcomposition. The assembly map is the canonical final transformation to p_* furnished by compact restriction.

## Proof sketch

Let D be the coefficient of A_S^asm. Co-Yoneda gives D(s)≃A_S^asm(I_s). Each I_s is compact, so T_S(I_s)=0 and A_S^asm(I_s)≃p_*I_s. The point-induction formula computes p_*I_s as the displayed path-kernel limit. All equivalences are natural in s, with first-variable inverse transport; hence they identify the full local system, not just its underlying fibers. Apply coefficient classification to all X and retain the assembly finality to identify the map. This supports the actual existing D_S and assembly-norm articles without adding a second induced-norm theorem.

## Depends on

- [The Spivak–Klein spectral local system](../dualizing-local-system.md)
- [The assembly fiber preserves all small colimits](assembly-fiber-preserves-all-small-colimits.md)
- [Pushforward of a parametrized spectrum](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)

## Proof depends on

- [Colimit functors on local systems are classified by spectral coefficients](spectral-local-system-colimit-functor-classification.md)
- [Path-kernel evaluation of spectral coefficients](path-kernel-coefficient-evaluation.md)
- [Point induction preserves compact spectra](point-induction-preserves-compact-spectra.md)
- [Generalized Tate cohomology as a compact-source colimit](generalized-tate-compact-source-colimit.md)
- [Finality of the assembly transformation](assembly-natural-transformation-finality.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Construct the full local-system coefficient equivalence and its compatibility with the assembly natural transformation. The point-set compact-Lie norm comparison is a separate construction.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iv),(v), full coefficient identification, author p29; Definition I.4.2, author pp27–28.
