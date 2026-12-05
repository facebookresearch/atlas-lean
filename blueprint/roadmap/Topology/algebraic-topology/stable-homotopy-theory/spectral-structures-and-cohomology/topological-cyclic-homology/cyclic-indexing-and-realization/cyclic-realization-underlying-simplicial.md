# Underlying cyclic realization is simplicial realization

For every cyclic diagram $F$ in an infinity-category admitting geometric realizations, forgetting the circle action on $|F|_{\mathrm{cyc}}$ gives a natural equivalence

$$|F|_{\mathrm{cyc}}\simeq\operatorname{colim}_{N(\Delta^{\mathrm{op}})}(j^{\mathrm{op}})^*F.$$

The right side uses the underlying simplicial diagram.

## Proof sketch

Apply cofinal reindexing to $N(j_\infty^{\mathrm{op}})$ in the definition of the paracyclic colimit. Restriction of the cyclic quotient along this embedding is precisely $(j^{\mathrm{op}})^*F$.

## Depends on

- [Cyclic realization with its circle action](cyclic-realization-with-circle-action.md)
- [Colimit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Proof depends on

- [The opposite simplex embedding is cofinal](paracyclic-simplex-cofinality.md)
- [Cofinal reindexing preserves infinity-categorical colimits](../../../../../../CategoryTheory/adjunctions-and-kan-extensions/infinity-kan-extensions/cofinality-colimit-invariance.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409; [published article](https://doi.org/10.4310/ACTA.2018.v221.n2.a1) and [checked PDF](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), PropositionB.5 p384, underlying-object identification.
