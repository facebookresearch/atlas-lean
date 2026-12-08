/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import PhyslibExt.Chemistry.Amounts.MolarMassComposition

/-! # Number-average and weight-average molar masses and dispersity -/

namespace WantedExt.Chemistry

open scoped BigOperators

/-- The number-average molar mass, weight-average molar mass and dispersity of finitely many
polymer chain classes, returned in that order. Counts are natural numbers with positive total;
zero-count classes are allowed. Every class molar mass is positive and expressed in one common
molar-mass unit. The values are
`Mn = (∑ i, N i * M i) / (∑ i, N i)`,
`Mw = (∑ i, N i * M i ^ 2) / (∑ i, N i * M i)`, and `D = Mw / Mn`.
All three values and their denominators are positive.

As in `Chemistry.Amounts.molarMass`, quantities are numerical values in consistently chosen
units; dimensions are not tracked by the types. Both averages have the common molar-mass unit,
and dispersity is dimensionless. The sources' “molecular weight” denotes molar mass here,
obtained by the same Avogadro scaling for each class, rather than mechanical force.

Sources: University of Cambridge DoITPoMS, *Polymer Basics*, “Molecular Weight”, subsections
“Number average molecular weight”, “Weight average molecular weight” and “Polydispersity Index”,
https://www.doitpoms.ac.uk/tlplib/polymerbasics/mw.php; mirrored in Engineering LibreTexts,
*Materials Science, TLP Library II*, 16: Polymer Basics, 16.a10: Molecular Weight,
https://eng.libretexts.org/Bookshelves/Materials_Science/TLP_Library_II/16%3A_Polymer_Basics/16.a10%3A_Molecular_Weight. -/
public def_wanted molarMassAverages {I : Type*} [Fintype I] (N : I → ℕ) (M : I → ℝ)
    (hN : 0 < ∑ i, N i) (hM : ∀ i, 0 < M i) :
    let C : ℝ := ∑ i, (N i : ℝ)
    let hC : 0 < C := by
      simpa only [C, Nat.cast_sum] using
        (Nat.cast_pos.mpr hN : (0 : ℝ) < (∑ i, N i : ℕ))
    let S : { s : ℝ // 0 < s } :=
      ⟨∑ i, (N i : ℝ) * M i, Chemistry.Amounts.sum_amount_mul_molarMass_pos
        (fun i => Nat.cast_nonneg (N i)) hC hM⟩
    { averages : ℝ × ℝ × ℝ //
      averages.1 = Chemistry.Amounts.molarMass (S : ℝ) C hC.ne' ∧
      averages.2.1 = (∑ i, (N i : ℝ) * M i ^ 2) / (S : ℝ) ∧
      averages.2.2 = averages.2.1 / averages.1 ∧
      0 < averages.1 ∧ 0 < averages.2.1 ∧ 0 < averages.2.2 }

end WantedExt.Chemistry
