# A spectral homotopy equalizer is a difference-map fiber

For two maps $f,g:A\rightrightarrows B$ of spectra, the homotopy equalizer $\operatorname{Eq}(f,g)$ is naturally equivalent to $\operatorname{fib}(f-g)$, with the difference taken in the coherent additive mapping structure.

## Proof sketch

Express the equalizer as the pullback of (f,g) against the diagonal B→B×B. The invertible additive matrix (b,c)↦(b−c,c) takes the diagonal to the second factor. Its pullback is the fiber of f−g, with naturality inherited from the matrix and stable finite limits.

## Depends on

- [The category of spectra](../../../spectra.md)

## Proof depends on

- [Stable spectral cofibers are suspended fibers](stable-spectral-cofiber-fiber-comparison.md)

## Expansion

Provide the selected-model comparison for finite spectral biproducts, coherent addition and derived pullbacks. Equality of homotopy classes or an ordinary strict equalizer does not construct this equivalence.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked source](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Proposition II.1.9 proof, p246, explicitly identifies the difference fiber and equalizer; the finite product calculation in Theorem II.4.10, p266.
