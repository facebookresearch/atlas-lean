# The assembly fiber as a compact-source cohomology colimit

Define A_S^asm(X)=fib(p_*X→T_S(X)). There is a natural equivalence A_S^asm(X)≃colim_(c→X in A_S/X) p_*c, carrying A_S^asm(X)→p_*X to the maps p_*c→p_*X. This holds for all X, including unbounded spectra, with no finiteness condition on S.

## Proof sketch

The category A_S/X is filtered and nonempty, so its nerve is contractible. For each compact-source arrow, exactness of p_* gives a fiber sequence p_*c→p_*X→p_*cofib(c→X). Filtered colimits in spectra preserve finite limits; the colimit of the middle constant diagram is p_*X. Therefore the colimit of the first terms is the fiber of p_*X→the displayed Tate colimit. The naturality is inherited from the coherent slice and its cofiber diagrams, exactly NS I.4.1(iii).

## Depends on

- [Generalized Tate cohomology as a compact-source colimit](generalized-tate-compact-source-colimit.md)
- [Pushforward of a parametrized spectrum](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectrum-pushforward.md)
- [The compact-source overcategory](compact-source-overcategory.md)

## Proof depends on

- [The compact-source overcategory is filtered](compact-source-overcategory-is-filtered.md)
- [Spectral colimits commute with finite exact limits](../../../../../../CategoryTheory/higher-categories/hermitian-k-theory/stable-completions/spectral-colimits-finite-exactness.md)

## Expansion

1. For a compact-source arrow $c\to X$, identify the fiber of
   $p_*X\to p_*\operatorname{cofib}(c\to X)$ with $p_*c$, naturally
   in the arrow and in $X$.
2. Prove that colimiting these fiber sequences over the filtered slice
   fixes the constant term $p_*X$ and identifies the third term with $T_S(X)$.
3. Identify the resulting fiber equivalence over $p_*X$, including the
   maps induced by changing the target of a compact-source arrow.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iii) proof, first fiber-colimit identity, author p. 28.
