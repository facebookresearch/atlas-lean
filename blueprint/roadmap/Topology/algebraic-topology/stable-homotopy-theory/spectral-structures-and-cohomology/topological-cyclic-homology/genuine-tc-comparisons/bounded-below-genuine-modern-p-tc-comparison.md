# Bounded-below genuine and modern p-typical TC agree

For a prime $p$ and genuine p-cyclotomic spectrum $X$ whose underlying spectrum is bounded below, its associated modern p-cyclotomic spectrum $uX$ satisfies a canonical natural equivalence $\mathrm{TC}^{\mathrm{gen}}(X,p)\simeq\mathrm{TC}(uX,p)$.

## Proof sketch

Pass the finite Frobenius fiber formula to the inverse limit and write $Y=UX$. Let $Z=Y^{tC_p}$ with the residual $C_{p^\infty}/C_p$-action, transported to $C_{p^\infty}$ along $[z]\mapsto z^p$. At stage $n\ge1$ this sends the subgroup $C_{p^n}/C_p$ onto $C_{p^{n-1}}$, compatibly with inclusions. The two restriction towers thus have terms $Y^{hC_{p^n}}$ and $Z^{hC_{p^{n-1}}}$, respectively. Their limits are $Y^{hC_{p^\infty}}$ and $Z^{hC_{p^\infty}}$; omitting finitely many initial stages does not change either limit. The limiting fiber is the modern $p$-typical TC fiber, with the same normalized Frobenius and canonical map.

## Depends on

- [Genuine p-typical topological cyclic homology](genuine-p-typical-topological-cyclic-homology.md)
- [From genuine to modern p-cyclotomic spectra](../genuine-cyclotomic-models/genuine-to-modern-p-cyclotomic-functor.md)
- [p-typical TC from the cyclotomic sphere](../cyclotomic-spectra-and-tc-maps/p-typical-topological-cyclic-homology.md)

## Proof depends on

- [Genuine TC is the limit of its finite stages](genuine-tc-is-the-limit-of-finite-stages.md)
- [The finite genuine TC Frobenius fiber](finite-genuine-tc-frobenius-fiber-formula.md)
- [The p-typical TC fiber formula](../cyclotomic-spectra-and-tc-maps/p-typical-tc-fiber-formula.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Prüfer homotopy fixed points as a limit of finite cyclic fixed points](../completion-and-fixed-point-comparisons/prufer-homotopy-fixed-points-as-cyclic-limit.md)

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [published text](https://www.intlpress.com/site/pub/files/_fulltext/journals/acta/2018/0221/0002/ACTA-2018-0221-0002-a001.pdf), Theorem II.4.10 and full proof, pp. 265–266.
- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409, [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Definition II.3.1 and the following description of the residual action, p. 257.
