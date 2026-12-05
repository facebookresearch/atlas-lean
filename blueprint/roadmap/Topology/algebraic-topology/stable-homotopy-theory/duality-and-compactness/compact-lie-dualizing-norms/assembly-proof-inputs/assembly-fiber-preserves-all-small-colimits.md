# The assembly fiber preserves all small colimits

For every U-small Kan complex S, the functor A_S^asm:C_S→Sp_U preserves all U-small colimits. On compact c it is canonically p_*c. No assertion that p_* itself preserves all colimits is made.

## Proof sketch

For a filtered diagram X_j, use the equivalence A_S/(colim_j X_j)≃colim_j A_S/X_j and the source's Fubini comparison for colimits to commute the two compact-source colimits. Thus A_S^asm preserves filtered colimits. The Tate localization and p_* are exact, hence their fiber is exact and preserves finite colimits. The compact Ind reconstruction and HTT 5.5.1.9 then imply preservation of every small colimit. For compact $c$, a representative equivalent to the identity on $c$ is final in the compact-source slice; the colimit therefore gives $p_*c$.

## Depends on

- [The assembly fiber as a compact-source cohomology colimit](assembly-fiber-compact-source-colimit.md)
- [Stability and presentability of spectral local systems](spectral-local-systems-stable-presentable.md)

## Proof depends on

- [Compact-source slices commute with filtered colimits](compact-source-overcategory-filtered-colimit.md)
- [Exact compact restriction determines colimit-preserving functors](exact-compact-restriction-colimit-extension.md)
- [Spectral colimits commute with finite exact limits](../../../../../../CategoryTheory/higher-categories/hermitian-k-theory/stable-completions/spectral-colimits-finite-exactness.md)
- [Generalized Tate cohomology as a compact-source colimit](generalized-tate-compact-source-colimit.md)

## Expansion

1. Compare the compact-source diagram over a filtered colimit with the
   category of elements of the individual compact-source diagrams.
2. Prove the Fubini comparison for the resulting two colimits of $p_*c$.
3. Show that the fiber functor is exact using exactness of both terms of
   the assembly transformation. Combine finite and filtered colimits
   to obtain all small colimits; identify its restriction on compact objects.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iii), full filtered-colimit calculation, author pp. 28–29.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 4.2.3.8 and Corollary 4.2.3.10; Proposition 5.5.1.9, pp. 457–458.
