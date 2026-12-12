/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Defs

/-!
# From discrete to continuous aperiodic tilings

Section 2 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): a rigid version `R_d` of the unit cube (Lemma 2.2), whose only tilings
of `ℝ^d` are translates of `ℤ^d`, turns an aperiodic tile `F ⊆ ℤ^d` into the aperiodic
continuous tile `F + R_d` (Theorem 2.1).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

open Bornology MeasureTheory
open MathlibExt.Combinatorics.PeriodicTilingConjectureWanted.PeriodicTilingConjecture

/-- **Lifting a discrete aperiodic tiling equation to a continuous one** (Greenfeld–Tao,
Theorem 2.1). -/
theorem exists_aperiodicContinuous_of_aperiodic {d : ℕ} (hd : 1 ≤ d) {F : Set (Fin d → ℤ)}
    (hfin : F.Finite) (hne : F.Nonempty) (h : IsAperiodicTilingEquation F) :
    ∃ σ : Set (Fin d → ℝ), IsBounded σ ∧ MeasurableSet σ ∧ 0 < volume σ ∧
      IsAperiodicContinuousTilingEquation σ := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling
