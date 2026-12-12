/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.TargetReproductionNumber
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-!
# Properties of the target reproduction number

The target reproduction number `T_S = ρ(K_S (I - K + K_S)⁻¹)` of a nonnegative next-generation
matrix `K` with targeted entries `S` is defined in
`Domains.Biology.Epidemiology.TargetReproductionNumber`; the statement below is the page's list of
its properties.

Source: P. van den Driessche, "Reproduction numbers of infectious disease models", Infectious
Disease Modelling 2(3) (2017), 288–303, Sections 3 and 4.1–4.2,
<https://doi.org/10.1016/j.idm.2017.06.002>; M. G. Roberts and J. A. P. Heesterbeek, Proc. R. Soc.
Lond. B 270 (2003), 1359–1364; Z. Shuai, J. A. P. Heesterbeek and P. van den Driessche,
J. Math. Biol. 67 (2013), 1067–1082.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.TargetReproductionNumberWanted

open Domains.Biology.Epidemiology.TargetReproductionNumber

variable {n : ℕ}

/-- **Properties of the target reproduction number.** Let `K ≥ 0` be a next-generation matrix and
`S` a set of targeted entries with `ρ(K - K_S) < 1`, so that `T_S` is defined.

1. If `S` is all the entries of row `i`, `T_S` is the type reproduction number of Roberts and
   Heesterbeek for type `i`, `e_iᵀ K (I - (I - e_i e_iᵀ) K)⁻¹ e_i`
   (`typeReproductionNumberRow`); if `S` is all the entries of column `i`, `T_S` is
   `e_iᵀ (I - K (I - e_i e_iᵀ))⁻¹ K e_i` (`typeReproductionNumberColumn`). For several rows or
   columns, `T_S` is by definition the target reproduction number itself, so no separate
   statement is made.
2. If `K` is irreducible, then `T_S < 1 ↔ R₀ < 1`, `T_S = 1 ↔ R₀ = 1` and `T_S > 1 ↔ R₀ > 1`.
3. Reducing every targeted entry by the common factor `1 - ε`, `ε ∈ [0, 1]`, brings the system
   below threshold exactly when `ε > 1 - 1 / T_S` (for `T_S > 0`): `1 - 1 / T_S` is the
   critical control effort on the targeted entries.

Source: van den Driessche (2017), Sections 3 and 4.1–4.2; Roberts and Heesterbeek (2003);
Shuai, Heesterbeek and van den Driessche (2013). -/
theorem_wanted target_reproduction_number_properties {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : ∀ i j, 0 ≤ K i j) {S : Set (Fin n × Fin n)}
    (hS : reproductionNumber (K - targetedPart K S) < 1) :
    (∀ i : Fin n, S = {p | p.1 = i} →
      targetReproductionNumber K S = typeReproductionNumberRow K i) ∧
    (∀ i : Fin n, S = {p | p.2 = i} →
      targetReproductionNumber K S = typeReproductionNumberColumn K i) ∧
    (K.IsIrreducible →
      (targetReproductionNumber K S < 1 ↔ reproductionNumber K < 1) ∧
      (targetReproductionNumber K S = 1 ↔ reproductionNumber K = 1) ∧
      (1 < targetReproductionNumber K S ↔ 1 < reproductionNumber K)) ∧
    (0 < targetReproductionNumber K S → ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      (1 - 1 / targetReproductionNumber K S < ε ↔
        reproductionNumber (K - ε • targetedPart K S) < 1))

end WantedExt.Biology.Epidemiology.TargetReproductionNumberWanted
