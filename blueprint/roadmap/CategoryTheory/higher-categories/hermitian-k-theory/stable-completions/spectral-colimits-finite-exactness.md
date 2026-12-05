# Spectral colimits commute with finite exact limits

For a $U$-small $\infty$-category $I$ and a finite simplicial indexing shape $J$, the colimit functor $\operatorname{colim}_I\colon\operatorname{Fun}(I,\mathrm{Sp}_U)\to\mathrm{Sp}_U$ preserves $J$-limits. In particular filtered spectral colimits preserve bicartesian squares and fibre sequences.

## Proof sketch

The functor category of $I$-diagrams is stable with pointwise zero, fibres and cofibres. The colimit functor is left adjoint to the constant diagram functor and preserves finite colimits, hence preserves finite limits. Its finite-limit comparison is the asserted interchange since limits of diagrams of spectra are pointwise.

## Depends on

- [The category of spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)
- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Identify pointwise zero and bicartesian squares in the diagram category.
2. Construct the colimit–constant-diagram adjunction for U-small I.
3. Compare preservation of finite colimits with the finite-limit comparison, including the empty shape.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. The finite-(co)limit convention and commutation statement at the beginning of Section 6.5, pp. 134–135.
