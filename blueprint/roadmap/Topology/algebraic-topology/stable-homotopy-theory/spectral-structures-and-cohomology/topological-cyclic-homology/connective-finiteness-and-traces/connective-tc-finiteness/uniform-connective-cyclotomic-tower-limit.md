# Uniformly connective cyclotomic tower limits

Let $\cdots\to X_2\to X_1$ be a tower of integral cyclotomic spectra with connective underlying spectra. Its limit $X$ in $\mathrm{CycSp}$ is $(-1)$-connective, its underlying spectrum is the inverse limit of the underlying spectra of the $X_i$, and $\mathrm{TC}(X)\simeq\lim_i\mathrm{TC}(X_i)$.

## Proof sketch

First take the limit $L$ in circle-action spectra, where limits are computed on underlying spectra. For every prime $p$, homotopy fixed points for $C_p$ preserve that limit. For homotopy orbits, finite skeleta of a free $C_p$-resolution compute the orbits to any fixed degree on a uniformly bounded-below tower. The finite stages commute with limits in spectra; the approximation can be made one degree higher to allow for the one-degree connectivity loss of a tower limit. Passing to the norm cofiber gives $L^{tC_p}\simeq\lim_i X_i^{tC_p}$; the natural comparison respects the residual circle actions.

The precise limit clause for the lax equalizer is Nikolaus–Scholze Proposition II.1.5(v): if the base diagram admits a limit and the target functor $G$ in $\operatorname{LEq}(F,G)$ preserves it, then the diagram in $\operatorname{LEq}(F,G)$ admits a limit and the projection to the base preserves it. Here the target functor is the family of Tate functors. The projections induce the Frobenius maps $L\to\lim_i X_i^{tC_p}\simeq L^{tC_p}$. The lax-equalizer mapping-space formula gives the limit property: from any test object, both terms in its mapping-space equalizer are limits of the corresponding terms for the $X_i$. The Milnor sequence makes $L$ $(-1)$-connective, since all the $X_i$ are connective. Finally $\mathrm{TC}$ preserves the limit as a right adjoint.

## Depends on

- [Connective cyclotomic spectra](../cyclotomic-module-structures/connective-cyclotomic-subcategory.md)
- [Cyclotomic spectra as a lax equalizer](../../cyclotomic-spectra-and-tc-maps/cyclotomic-spectrum.md)
- [Topological cyclic homology from the cyclotomic sphere](../../cyclotomic-spectra-and-tc-maps/topological-cyclic-homology.md)

## Proof depends on

- [The finite-group Tate functor is exact](../../cyclotomic-spectra-and-tc-maps/finite-tate-functor-exact.md)
- [Mapping spaces in a lax equalizer](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/lax-equalizers/lax-equalizer-mapping-space.md)
- [Milnor exact sequence for a tower of spectra](../../../../milnor-exact-sequence-of-a-tower.md)
- [Trivial cyclotomic spectra are left adjoint to TC](../cyclotomic-module-structures/trivial-cyclotomic-tc-adjunction.md)
- [Right adjoints of infinity-categories preserve limits](../../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-right-adjoints-preserve-limits.md)

## Sources

- D. Clausen, A. Mathew and M. Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473; [arXiv:1803.10897v2](https://arxiv.org/pdf/1803.10897v2), Remark 2.8 and Definition 2.9, p. 9 of the author version, for the tower, finite-skeletal Tate argument and TC adjunction.
- T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), 203–409; [arXiv:1707.01799v2](https://arxiv.org/pdf/1707.01799v2), Proposition II.1.5(ii), (v) and Definition II.1.6(i), pp. 33–35 of the author version, for the coherent mapping-space and limit comparisons.
