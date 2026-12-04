# The opposite simplex embedding is cofinal

The functor $N(j_\infty^{\mathrm{op}}):N(\Delta^{\mathrm{op}})\to N(\Lambda_\infty^{\mathrm{op}})$ is cofinal. Thus simplicial restriction computes paracyclic colimits wherever these colimits exist.

## Proof sketch

Higher Quillen TheoremA tests the opposite of $\mathcal C_T=\Delta\times_{\Lambda_\infty}(\Lambda_\infty)_{/T}$. Each object has fundamental-region image of diameter at most one. In a chain of morphisms these images are nested, so every nerve simplex lies in a closed-interval subcategory $U_k$. The entire nerve is the filtered union of the consecutive finite unions, which are weakly contractible by the preceding lemma. Opposite nerves have the same homotopy type. TheoremA gives cofinality; cofinal reindexing gives the colimit statement.

## Depends on

- [The simplex embedding into paracyclic indexing](simplex-to-paracyclic-functor.md)
- [Cofinal functor of infinity-categories](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinal-functor.md)
- [Nerve of a category](../../../../../simplicial-homotopy-theory/nerve-of-category.md)

## Proof depends on

- [Consecutive paracyclic interval covers are contractible](paracyclic-consecutive-cover-contractibility.md)
- [Filtered unions preserve weak contractibility](filtered-simplicial-weak-contractibility.md)
- [Higher Quillen Theorem A](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/higher-quillen-theorem-a.md)
- [Cofinal reindexing preserves infinity-categorical colimits](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), TheoremB.3 pp382–383. Closed intervals replace the incomplete half-open cover in the printed proof.
