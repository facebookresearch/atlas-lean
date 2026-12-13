/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Engineering.Process.Drying
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Water-only removal and wet-basis solids fraction

Removing water without producing or consuming either component concentrates
the dry solids exactly when there are solids to concentrate and water
actually leaves. For initial dry-solids mass `S ≥ 0` and water mass `W ≥ 0`,
with `E` units of water removed (`0 ≤ E ≤ W`), the final masses are `S` and
`W - E`; with positive retained mass `S + W - E`, the final wet-basis solids
fraction `1 - wetBasis (W - E) S` exceeds the initial fraction
`1 - wetBasis W S` if and only if `S > 0` and `E > 0`. The strict comparison
is the positive-denominator comparison of the two moisture fractions, which
reduces to `0 < E * S`.

## Main results

- `PhyslibExt.Chemistry.water_removal_increases_solids_fraction_iff`: the
  final wet-basis solids fraction exceeds the initial fraction if and only
  if `S > 0` and `E > 0`.

## References

- D. Seth, *Introduction to Material and Energy Balance*, §§3.2 and
  3.4–3.5.2 (total and component balances), and §3.6, Problem 1
  (milk solids),
  https://ebooks.inflibnet.ac.in/ftp02/chapter/introduction-to-material-and-energy-balance/
- OpenStax, *Elementary Algebra 2e*, §2.7, “Solve Inequalities using the
  Division and Multiplication Properties of Inequality”
  (positive-denominator comparison),
  https://openstax.org/books/elementary-algebra-2e/pages/2-7-solve-linear-inequalities
- FAO, *Grain Storage Techniques*, Chapter 5, “Drying Mechanisms”
  (drying context), https://www.fao.org/4/t1838e/t1838e0u.htm
-/

@[expose] public section

namespace PhyslibExt.Chemistry

open Engineering.Process.Drying

/-- Let `S ≥ 0` and `W ≥ 0` be the initial dry-solids and water masses. Suppose only
`E` units of water leave, with `0 ≤ E ≤ W`, and neither component is produced or
consumed. The component balance therefore gives final masses `S` and `W - E`.
If the retained mass `S + W - E` is positive, the final wet-basis solids fraction
exceeds the initial fraction if and only if `S > 0` and `E > 0`. Solids fractions
are the complements of `wetBasis`, with water as its first argument. Initial
mass positivity follows from positive retained mass and nonnegative removal.

Sources: D. Seth, *Introduction to Material and Energy Balance*, §§3.2 and
3.4–3.5.2 (total and component balances), and §3.6, Problem 1 (milk solids);
OpenStax, *Elementary Algebra 2e*, §2.7, “Solve Inequalities using the Division
and Multiplication Properties of Inequality” (positive-denominator comparison);
FAO, *Grain Storage Techniques*, Chapter 5, “Drying Mechanisms” (drying context).
-/
public theorem water_removal_increases_solids_fraction_iff {S W E : ℝ}
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hE : 0 ≤ E) (hEW : E ≤ W)
    (hretained : 0 < S + W - E) :
    (1 - wetBasis W S < 1 - wetBasis (W - E) S) ↔ 0 < S ∧ 0 < E := by
  have hWfin : 0 ≤ W - E := sub_nonneg.mpr hEW
  have hB : 0 < (W - E) + S :=
    lt_of_le_of_ne (add_nonneg hWfin hS) (by intro hcon; linarith)
  have hA : 0 < W + S :=
    lt_of_le_of_ne (add_nonneg hW hS) (by intro hcon; linarith)
  have hsub : (1 - wetBasis W S < 1 - wetBasis (W - E) S) ↔
      wetBasis (W - E) S < wetBasis W S := by
    constructor <;> intro h <;> linarith
  rw [hsub]
  unfold wetBasis
  rw [div_lt_div_iff₀ hB hA]
  have hkey : W * ((W - E) + S) - (W - E) * (W + S) = E * S := by ring
  constructor
  · intro h
    have hES : 0 < E * S := by linarith
    rw [mul_pos_iff] at hES
    rcases hES with ⟨hE', hS'⟩ | ⟨hE', hS'⟩
    · exact ⟨hS', hE'⟩
    · exfalso
      have hnn : 0 ≤ E + S := add_nonneg hE hS
      linarith
  · rintro ⟨hS', hE'⟩
    have hES : 0 < E * S := mul_pos hE' hS'
    linarith

end PhyslibExt.Chemistry
