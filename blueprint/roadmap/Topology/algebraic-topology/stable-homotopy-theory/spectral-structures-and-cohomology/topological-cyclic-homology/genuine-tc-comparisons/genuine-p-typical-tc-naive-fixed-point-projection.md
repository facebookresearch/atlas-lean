# Genuine p-typical TC maps to underlying Prüfer fixed points

For every genuine p-cyclotomic spectrum $X$, there is a canonical map $\mathrm{TC}^{\mathrm{gen}}(X,p)\to(UX)^{hC_{p^\infty}}$. It is induced by restricting the limit cone to the Frobenius-only subcategory and then applying the genuine-to-Borel fixed-point maps.

## Construction

Use the homotopy limit of the genuine fixed-point diagram indexed by $I_p$, with both $R$ and $F$. Restrict its limiting cone along $F_p\subset I_p$, the subcategory with all the same objects and only Frobenius arrows. These arrows are inclusions of genuine fixed points. The Borel-completion unit in the genuine Prüfer category restricts compatibly to the finite subgroups; on fixed points it carries each inclusion to the restriction map on homotopy fixed points. This gives the composite

$$\mathrm{TC}^{\mathrm{gen}}(X,p)\longrightarrow
  \lim_F X^{C_{p^n}}\longrightarrow
  \lim_n(UX)^{hC_{p^n}}\simeq(UX)^{hC_{p^\infty}}.$$

The first arrow forgets the restriction maps, not the Frobenius maps. This is the projection used in the integral construction.

## Depends on

- [Genuine p-typical topological cyclic homology](genuine-p-typical-topological-cyclic-homology.md)
- [Borel completion and its fixed-point comparison](../../../../homotopy-theory/equivariant-homotopy-theory/fixed-points-and-burnside-rings/geometric-and-categorical-fixed-points/borel-completion-fixed-point-comparison.md)
- [Homotopy fixed points of a spectrum with group action](../../../stable-structure/homotopy-groups-and-t-structures/homotopy-fixed-points-of-spectrum.md)

## Proof depends on

- [Genuine TC is the limit of its finite stages](genuine-tc-is-the-limit-of-finite-stages.md)
- [The restriction–Frobenius tower of genuine p-cyclotomic spectra](genuine-cyclotomic-restriction-frobenius-tower.md)
- [Limit in an infinity-category](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Prüfer homotopy fixed points as a limit of finite cyclic fixed points](../completion-and-fixed-point-comparisons/prufer-homotopy-fixed-points-as-cyclic-limit.md)

## Sources

- Thomas Nikolaus and Peter Scholze, *On topological cyclic homology*, Acta Mathematica 221 (2018), 203–409, [published edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem II.2.7 and its proof, pp. 250–251, and Definition II.2.15(i) and the following Borel-completion discussion, p. 256; Definition II.4.4, pp. 262–263, for the genuine TC model, and diagram (1), p. 266, for the integral comparison.
- Andrew J. Blumberg and Michael A. Mandell, *The homotopy theory of cyclotomic spectra*, Geometry & Topology 19 (2015), 3105–3147, [published article](https://msp.org/gt/2015/19-6/gt-v19-n6-p02-p.pdf), Definitions 6.1–6.3, pp. 3132–3133, for the fixed-point diagrams with both arrows and with Frobenius alone.
- Bjørn Ian Dundas, Thomas G. Goodwillie and Randy McCarthy, *The Local Structure of Algebraic K-Theory*, Springer (2013), [published book](https://doi.org/10.1007/978-1-4471-4393-2), Definition 6.4.3.1, p. 261, and the compatibility sentence on p. 262 explicitly give the composite for topological Hochschild spectra; Lemma 6.4.3.2 uses this bottom map.
