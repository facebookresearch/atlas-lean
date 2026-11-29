/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.QuasilinearMechanism

import Mathlib.Tactic

open MathlibExt.GameTheory.MechanismDesign QuasilinearMechanism

/-- Against zero bids, the sole positive bidder wins the Vickrey auction. -/
theorem winner_update_zero {n : ℕ} [Nonempty (Fin n)] (i : Fin n) {z : ℝ} (hz : 0 < z) :
    vickreyWinner (Function.update 0 i z) = i := by
  have hm : vickreyWinner (Function.update 0 i z) ∈ Finset.univ.filter
      (fun k => ∀ j, (Function.update (0 : Fin n → ℝ) i z) j ≤
        (Function.update (0 : Fin n → ℝ) i z) k) :=
    Finset.min'_mem _ _
  have hmax := (Finset.mem_filter.mp hm).2
  by_contra hne
  have h1 : (Function.update (0 : Fin n → ℝ) i z)
      (vickreyWinner (Function.update 0 i z)) = 0 := by
    simp only [Function.update_of_ne hne, Pi.zero_apply]
  have h2 : (Function.update (0 : Fin n → ℝ) i z) i = z := Function.update_self _ _ _
  have h3 := hmax i
  rw [h2, h1] at h3
  exact absurd h3 (not_le_of_gt hz)

/-- Against zero bids, the winner of the Vickrey auction pays `0`. -/
theorem price_update_zero {n : ℕ} [Nonempty (Fin n)] (i : Fin n) {z : ℝ} (hz : 0 < z) :
    vickreyPrice (Function.update 0 i z) = 0 := by
  rw [vickreyPrice, winner_update_zero i hz]
  split_ifs with h
  · have himg : (Finset.univ.erase i).image (Function.update (0 : Fin n → ℝ) i z) = {0} := by
      apply Finset.Subset.antisymm
      · intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨j, hj, rfl⟩ := hy
        rw [Finset.mem_erase] at hj
        simp [Function.update_of_ne hj.1]
      · obtain ⟨x, hx⟩ := h
        rw [Finset.mem_image] at hx
        obtain ⟨j, hj, rfl⟩ := hx
        rw [Finset.mem_erase] at hj
        have hval : (Function.update (0 : Fin n → ℝ) i z) j = 0 := by
          simp [Function.update_of_ne hj.1]
        intro y hy
        rw [Finset.mem_singleton] at hy
        rw [hy, Finset.mem_image]
        exact ⟨j, Finset.mem_erase.mpr hj, hval⟩
    simp only [himg, Finset.max'_singleton]
  · rfl

/-- With three bidders, the Vickrey auction is DSIC in the sense of the landed `DSIC`
predicate. -/
example : DSIC (vickrey 3).alloc (vickrey 3).pay :=
  (isDSIC_iff_dsic (vickrey 3)).mp (vickrey_isDSIC (by norm_num))

/-- A sole bidder with value `5` bidding `5` against zero bids wins, pays `0`, and gets
utility `5`; the other bidders get `0`. -/
example :
    (vickrey 3).utility 0 5 (Function.update 0 0 5) = 5 ∧
      (vickrey 3).utility 1 3 (Function.update 0 0 5) = 0 := by
  rw [vickrey_utility, vickrey_utility]
  simp only [vickreyUtility, winner_update_zero 0 (show (0 : ℝ) < 5 by norm_num),
    price_update_zero 0 (show (0 : ℝ) < 5 by norm_num)]
  norm_num

/-- The Vickrey auction with three bidders is normalized and individually rational. -/
example : (vickrey 3).IsNormalized ∧ (vickrey 3).IsIndividuallyRational :=
  ⟨vickrey_isNormalized, vickrey_isIndividuallyRational (by norm_num)⟩

/-- `ofStrategies` reads a negative bid as `0` and a positive bid as itself: with the
report-echoing outcome function, the allocation at a negative constant profile is `0`
and at the constant profile `2` is `2`. -/
example :
    (QuasilinearMechanism.ofStrategies (X := Set.univ)
        (fun a : Fin 2 → NNReal => (fun i => (a i : ℝ), fun _ => 0))
        (fun _ => Set.mem_univ _) (fun _ v => v)).alloc (fun _ => -3) = 0 ∧
      (QuasilinearMechanism.ofStrategies (X := Set.univ)
        (fun a : Fin 2 → NNReal => (fun i => (a i : ℝ), fun _ => 0))
        (fun _ => Set.mem_univ _) (fun _ v => v)).alloc (fun _ => 2) = fun _ => 2 := by
  constructor <;> funext i <;> simp [QuasilinearMechanism.ofStrategies]

/-- The first-price auction with two bidders is not DSIC. -/
example : ¬ (firstPrice 2).IsDSIC := firstPrice_not_isDSIC

#print axioms QuasilinearMechanism.isDSIC_iff_dsic
#print axioms QuasilinearMechanism.isDSIC_iff_forall_isIncentiveCompatibleOn
#print axioms QuasilinearMechanism.isDSIC_iff_isDominantStrategyIncentiveCompatible
#print axioms QuasilinearMechanism.toDirect_ofStrategies
#print axioms QuasilinearMechanism.isDSIC_ofStrategies
#print axioms QuasilinearMechanism.vickrey_utility
#print axioms QuasilinearMechanism.vickrey_isDSIC
#print axioms QuasilinearMechanism.vickrey_isIndividuallyRational
#print axioms QuasilinearMechanism.vickrey_isNormalized
#print axioms QuasilinearMechanism.firstPrice_utility_update_zero
#print axioms QuasilinearMechanism.firstPrice_utility_lt
#print axioms QuasilinearMechanism.firstPrice_not_isDSIC
