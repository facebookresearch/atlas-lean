# Spectral colimits commute with finite exact limits

For a small infinity-category $I$ and a finite simplicial indexing
shape $J$, the colimit functor $\operatorname{colim}_I:
\operatorname{Fun}(I,\mathrm{Sp})\to\mathrm{Sp}$ preserves $J$-limits.
In particular filtered spectral colimits preserve bicartesian
squares and fiber sequences.

## Proof sketch

Both spectra and the functor category of $I$-diagrams of spectra are
stable: the latter has pointwise zero, fibers and cofibers. The colimit
functor is left adjoint to the constant diagram functor, so it preserves
finite colimits. Between stable infinity-categories this is equivalent to
preserving finite limits. Its finite-limit comparison is the asserted
interchange because the $J$-limit of $I$-diagrams is pointwise.

## Depends on

- [The category of spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)

## Proof depends on

- [Exact functors between stable infinity-categories](../../stable-infinity-categories/exact-functor-characterization.md)
- [Limits and colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Compare zero objects and bicartesian squares in the spectral functor
   category with their evaluations in the chosen spectrum localization.
2. Construct the colimit–constant adjunction and verify that the colimit
   functor preserves zero and finite cofibers, hence is exact.
3. Identify the pointwise limit comparison for finite diagrams, including
   pullback squares and the fiber sequence of a map.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. The finite-(co)limit convention and commutation statement at the beginning of Section 6.5, pp. 134–135.
- Emily Riehl and Dominic Verity, *Elements of Infinity-Category Theory*, Cambridge University Press (2022) — [source edition](https://emilyriehl.github.io/files/elements.pdf), Theorem 4.4.12 and Remark 4.4.13, in particular the preservation of finite colimits by finite limits.
