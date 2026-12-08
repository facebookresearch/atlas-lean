# Spanier–Whitehead duality for finite spectra

If X is a finite spectrum, the canonical map DX∧Y→F(X,Y) is an equivalence for every
spectrum Y. The dual DX is finite.

## Proof sketch

In the chosen symmetric-spectrum localization, the comparison is
adjoint to the map $DX\wedge Y\wedge X\to Y$ that interchanges
$Y$ and $X$ and uses evaluation. For a shifted unit the function
adjunction identifies this map with tensoring by the inverse unit.
For fixed $Y$ the comparison is a natural map of exact contravariant
functors; it is closed under cofibers and retracts. Induction on the
actual sphere cells therefore proves it for every finite spectrum.

To see separately that $DX$ is finite, dualize each sphere-cell
attachment. A shifted sphere dualizes to the opposite shift and the
attachment becomes a fiber sequence of duals. Compact spectra are
closed under finite colimits and shifts; in a stable category this
also gives closure under fibers of maps between compact spectra.
Starting at zero, all the resulting duals are compact. Dualizing a
retraction gives a retraction, and the finite–compact characterization
identifies $DX$ as finite. The formal closed-category proof does not
require identifying HSS spectra with EKMM modules.

## Depends on

- [The Spanier–Whitehead dual spectrum](spanier-whitehead-dual.md)
- [Finite spectra](../finite-spectra.md)
- [The smash–function-spectrum adjunction](../spectrum-models-and-adjunctions/smash-function-adjunction.md)

## Proof depends on

- [The canonical duality smash–function comparison](finite-cell-duality-proof-inputs/canonical-duality-smash-function-comparison.md)
- [Canonical duality of shifted spheres](finite-cell-duality-proof-inputs/shifted-spheres-have-the-canonical-duality-comparison.md)
- [The duality comparison is closed under finite cells and retracts](finite-cell-duality-proof-inputs/duality-comparison-closed-under-finite-cells-and-retracts.md)
- [Stable exactness of derived smash and function spectra](finite-cell-duality-proof-inputs/derived-smash-and-function-preserve-stable-exact-sequences.md)
- [Finite spectra are the compact spectra](finite-spectrum-compactness.md)
- [Small colimits of compact objects](../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/compact-objects-small-colimits.md)

## Sources

- Elmendorf–Kriz–Mandell–May, Rings, Modules, and Algebras in Stable Homotopy Theory, Math. Surveys and Monographs 47, AMS, 1997 — [checked edition](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), III §7, Theorem 7.9 and proof.
- Douglas Ravenel, Nilpotence and Periodicity in Stable Homotopy Theory, Princeton, 1992 — [checked edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Theorem 5.2.1(i), (vi).
- Lewis, May, Steinberger and McClure, *Equivariant Stable Homotopy Theory*, LNM 1213, Springer (1986) — [published source](https://doi.org/10.1007/BFb0075778), Chapter III, Theorem 1.6 and Lemma 2.5, for the formal duality argument.
