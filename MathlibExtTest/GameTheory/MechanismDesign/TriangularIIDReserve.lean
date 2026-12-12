/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.TriangularIIDReserve
import MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction
import Mathlib.Tactic.NormNum

/-! # Clients of `OPT = AR` for identical finite triangular buyers

* **A triangular law with a top atom.** `TRI(2, 1/2)` is `triLaw θ₀` with top `2` and scale `2`,
  so its top atom has mass `1/2`. For two buyers:
  - `OPT = AR = 3/2 = 2 (1 - (1/2)^2)`, and the reserve `2` attains it;
  - both buyers sit on the top atom with probability `1/4 > 0`, which is a tie at the reserve;
  - at that profile the ties-buy receipt is at least `2`, while the strict-reserve auction of
    `SingleItemReserveAuction` allocates nothing;
  - a reserve above `2` earns `0`.
* **One buyer.** `OPT = AR = v q`: for `TRI(2, 1/2)` this is `1`.
* **A point mass.** For two buyers with value `3`, `OPT = AR = 3`; they tie with probability `1`.
* **The degenerate top `0`.** For the point mass at `0`, `OPT = AR = 0`; no ratio is formed.
* **Countercontrol.** The naive value `n v q` (`= 2` here) is not the benchmark `3/2`.
-/

open MeasureTheory Set
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.TriangularIIDReserve

/-- `TRI(2, 1/2)`: top `2`, scale `2`, top atom of mass `2 / (2 + 2) = 1/2`. -/
noncomputable def θ₀ : TriParam := ⟨2, 2, by norm_num, by norm_num⟩

theorem h₀ : IsFiniteTriangularLawWith (triLaw θ₀) 2 (1 / 2) := by
  have h := IsFiniteTriangularLawWith.tri θ₀
  have hq : θ₀.r / (θ₀.v + θ₀.r) = 1 / 2 := by simp only [θ₀]; norm_num
  rwa [hq] at h

theorem tri_two_ar :
    anonymousReserveBenchmark (fun _ : Fin 2 => triLaw θ₀) = ENNReal.ofReal (3 / 2) := by
  rw [anonymousReserveBenchmark_iid h₀]; norm_num

theorem tri_two_opt :
    BulowKlemperer.rawOptimalRevenue (triLaw θ₀) 2 = ENNReal.ofReal (3 / 2) := by
  rw [rawOptimalRevenue_iid_finiteTriangular h₀]; norm_num

theorem tri_two_reserve_attains :
    anonymousReserveRevenue (fun _ : Fin 2 => triLaw θ₀) 2 = ENNReal.ofReal (3 / 2) := by
  rw [anonymousReserveRevenue_iid_top h₀]; norm_num

/-- Both buyers sit on the top atom with probability `1/4`. -/
theorem tri_two_tie :
    (Measure.pi fun _ : Fin 2 => triLaw θ₀).real (Set.univ.pi fun _ => {2}) = 1 / 4 := by
  have := h₀.isProbabilityMeasure
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def, h₀.real_singleton_top, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- At the all-top profile the ties-buy reserve `2` sells at a price of at least `2`. -/
theorem tie_receipt : 2 ≤ reserveReceipt 2 (fun _ : Fin 2 => (2 : ℝ)) := by
  rw [reserveReceipt_eq]
  split_ifs with h
  · exact le_max_left _ _
  · exact absurd le_rfl h

/-- At the same profile the strict-reserve auction allocates nothing. -/
theorem tie_strict_alloc (i : Fin 2) :
    MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction.reserveAlloc 2
      (fun _ : Fin 2 => (2 : ℝ)) i = 0 := by
  simp [MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction.reserveAlloc,
    MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction.scoreAlloc,
    MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction.scoreWinAlloc,
    MathlibExt.GameTheory.MechanismDesign.SingleItemOptimalAuction.IsScoreWinner,
    MathlibExt.GameTheory.MechanismDesign.SingleItemReserveAuction.reserveScore]

theorem tri_two_above_top :
    anonymousReserveRevenue (fun _ : Fin 2 => triLaw θ₀) (5 / 2) = 0 :=
  anonymousReserveRevenue_iid_of_top_lt h₀ (by norm_num)

theorem tri_two_ratio :
    BulowKlemperer.rawOptimalRevenue (triLaw θ₀) 2 /
      anonymousReserveBenchmark (fun _ : Fin 2 => triLaw θ₀) = 1 :=
  (rawOptimalRevenue_div_ar_iid h₀ (by norm_num)).2.2

/-- One buyer: `OPT = AR = v q = 1`. -/
theorem tri_one :
    BulowKlemperer.rawOptimalRevenue (triLaw θ₀) 1 = ENNReal.ofReal 1 ∧
      anonymousReserveBenchmark (fun _ : Fin 1 => triLaw θ₀) = ENNReal.ofReal 1 := by
  rw [rawOptimalRevenue_iid_finiteTriangular h₀, anonymousReserveBenchmark_iid h₀]
  norm_num

/-- Two buyers with the point mass `3`: `OPT = AR = 3`. -/
theorem dirac_three :
    BulowKlemperer.rawOptimalRevenue (Measure.dirac (3 : ℝ)) 2 = ENNReal.ofReal 3 ∧
      anonymousReserveBenchmark (fun _ : Fin 2 => Measure.dirac (3 : ℝ)) =
        ENNReal.ofReal 3 := by
  have h := IsFiniteTriangularLawWith.dirac (v := (3 : ℝ)) (by norm_num)
  rw [rawOptimalRevenue_iid_finiteTriangular h, anonymousReserveBenchmark_iid h]
  norm_num

/-- The point mass at `0`: `OPT = AR = 0`, so no ratio is formed. -/
theorem dirac_zero :
    BulowKlemperer.rawOptimalRevenue (Measure.dirac (0 : ℝ)) 2 = 0 ∧
      anonymousReserveBenchmark (fun _ : Fin 2 => Measure.dirac (0 : ℝ)) = 0 := by
  have h := IsFiniteTriangularLawWith.dirac (v := (0 : ℝ)) le_rfl
  rw [rawOptimalRevenue_iid_finiteTriangular h, anonymousReserveBenchmark_iid h]
  simp

/-- Countercontrol: the naive value `n v q = 2` is not the benchmark. -/
theorem not_naive :
    anonymousReserveBenchmark (fun _ : Fin 2 => triLaw θ₀) ≠
      ENNReal.ofReal (2 * 2 * (1 / 2)) := by
  rw [tri_two_ar]
  intro h
  have := (ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)).1 h
  norm_num at this

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.rawOptimalRevenue_eq_anonymousReserveBenchmark_iid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rawOptimalRevenue_eq_anonymousReserveBenchmark_iid

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.isGreatest_iid_finiteTriangular_optimalRevenue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isGreatest_iid_finiteTriangular_optimalRevenue

end MathlibExtTest.GameTheory.MechanismDesign.TriangularIIDReserve
