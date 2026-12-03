/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.ApproximateCoupling

/-!
# Tests for approximate couplings

Point masses on `ℕ` and on an arbitrary type, a map that merges `0` and `1`, and a fair coin. Each
coupling and its disagreement probability is computed directly from `PMF.pure`, `PMF.map` and
`PMF.toOuterMeasure`, and is connected to `CoupledWithin` only through `coupledWithin_iff`. The
public theorems are then applied to the same examples.
-/

open scoped ENNReal

namespace MathlibExtTest.Probability.ApproximateCoupling

open MathlibExt.Probability.TotalVariationCoupling

/-! ### Point masses -/

/-- A point mass is coupled with itself within `0` by the diagonal point mass. -/
theorem pure_self (a : ℕ) : CoupledWithin (PMF.pure a) (PMF.pure a) 0 := by
  refine coupledWithin_iff.mpr ⟨PMF.pure (a, a), PMF.pure_map _ _, PMF.pure_map _ _, ?_⟩
  rw [PMF.toOuterMeasure_pure_apply, ite_eq_right]
  exact fun h => h rfl

example (a : ℕ) : CoupledWithin (PMF.pure a) (PMF.pure a) 0 :=
  coupledWithin_zero_iff.mpr rfl

/-- Point masses at distinct points: every coupling makes the coordinates differ almost surely,
so they are coupled within `ε` exactly when `1 ≤ ε`. -/
theorem pure_pure_iff {α : Type*} {a b : α} (hab : a ≠ b) (ε : ℝ≥0∞) :
    CoupledWithin (PMF.pure a) (PMF.pure b) ε ↔ 1 ≤ ε := by
  rw [coupledWithin_iff]
  constructor
  · rintro ⟨r, h₁, h₂, hr⟩
    have hsupp : r.support ⊆ {x : α × α | x.1 ≠ x.2} := by
      intro x hx
      have hx₁ : x.1 ∈ (r.map Prod.fst).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
      have hx₂ : x.2 ∈ (r.map Prod.snd).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
      rw [h₁, PMF.mem_support_pure_iff] at hx₁
      rw [h₂, PMF.mem_support_pure_iff] at hx₂
      show x.1 ≠ x.2
      rw [hx₁, hx₂]
      exact hab
    rwa [(r.toOuterMeasure_apply_eq_one_iff _).mpr hsupp] at hr
  · intro hε
    refine ⟨PMF.pure (a, b), PMF.pure_map _ _, PMF.pure_map _ _, ?_⟩
    rw [PMF.toOuterMeasure_pure_apply, ite_eq_left (show (a, b) ∈ {x : α × α | x.1 ≠ x.2} from hab)]
    exact hε

/-- The point masses at `0` and `1` are not coupled within `0`. -/
example : ¬ CoupledWithin (PMF.pure (0 : ℕ)) (PMF.pure 1) 0 := by
  rw [pure_pure_iff Nat.zero_ne_one]
  simp

/-- The same through `coupledWithin_zero_iff`: the two point masses differ at `0`. -/
example : ¬ CoupledWithin (PMF.pure (0 : ℕ)) (PMF.pure 1) 0 := fun h => by
  have h0 := congrArg (fun p : PMF ℕ => p 0) (coupledWithin_zero_iff.mp h)
  simp at h0

/-! ### Symmetry and monotonicity -/

/-- Exchanging the two distinct point masses keeps the threshold `1`. -/
example (ε : ℝ≥0∞) :
    CoupledWithin (PMF.pure (1 : ℕ)) (PMF.pure 0) ε ↔
      CoupledWithin (PMF.pure (0 : ℕ)) (PMF.pure 1) ε := by
  rw [pure_pure_iff Nat.one_ne_zero, pure_pure_iff Nat.zero_ne_one]

example : CoupledWithin (PMF.pure (1 : ℕ)) (PMF.pure 0) 1 :=
  ((pure_pure_iff Nat.zero_ne_one 1).mpr le_rfl).symm

/-- Every bound of at least `1` works for the distinct point masses, `∞` included. -/
example : CoupledWithin (PMF.pure (0 : ℕ)) (PMF.pure 1) ∞ :=
  (pure_pure_iff Nat.zero_ne_one ∞).mpr le_top

example : CoupledWithin (PMF.pure (0 : ℕ)) (PMF.pure 1) ∞ :=
  ((pure_pure_iff Nat.zero_ne_one 1).mpr le_rfl).mono le_top

/-- No bound below `1` works, so monotonicity cannot be reversed. -/
example : ¬ CoupledWithin (PMF.pure (0 : ℕ)) (PMF.pure 1) 2⁻¹ := by
  rw [pure_pure_iff Nat.zero_ne_one]
  exact not_le.mpr (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)

/-! ### A map that merges two points -/

/-- Halving merges `0` and `1`, so the images of their point masses agree. -/
theorem map_half_pure_zero_eq :
    (PMF.pure (0 : ℕ)).map (· / 2) = (PMF.pure (1 : ℕ)).map (· / 2) :=
  calc (PMF.pure (0 : ℕ)).map (· / 2) = PMF.pure (0 / 2) := PMF.pure_map _ _
    _ = PMF.pure (1 / 2) := congrArg PMF.pure (by decide)
    _ = (PMF.pure (1 : ℕ)).map (· / 2) := (PMF.pure_map (· / 2) 1).symm

/-- Transporting the coupling `PMF.pure (0, 1)` by halving both coordinates gives the diagonal
point mass `PMF.pure (0, 0)`: the disagreement probability drops from `1` to `0`. -/
example : ((PMF.pure ((0 : ℕ), (1 : ℕ))).map (Prod.map (· / 2) (· / 2))).toOuterMeasure
    {x : ℕ × ℕ | x.1 ≠ x.2} = 0 := by
  rw [PMF.pure_map, PMF.toOuterMeasure_pure_apply, ite_eq_right]
  exact fun h => h rfl

/-- `CoupledWithin.map` keeps the bound `1` through the merging map. -/
example : CoupledWithin ((PMF.pure (0 : ℕ)).map (· / 2)) ((PMF.pure 1).map (· / 2)) 1 :=
  ((pure_pure_iff Nat.zero_ne_one 1).mpr le_rfl).map (· / 2)

/-- The merged images are equal, hence coupled within `0`, although the original point masses are
coupled within no bound below `1`: the common map keeps a bound without making it optimal. -/
example : CoupledWithin ((PMF.pure (0 : ℕ)).map (· / 2)) ((PMF.pure 1).map (· / 2)) 0 :=
  coupledWithin_zero_iff.mpr map_half_pure_zero_eq

/-! ### A nonzero bound -/

/-- A fair coin on `Bool`. -/
noncomputable def fairCoin : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

theorem fairCoin_apply (b : Bool) : fairCoin b = 2⁻¹ := rfl

/-- A fair coin and the point mass at `true`: every coupling makes the coordinates differ with
probability exactly `1/2`, so they are coupled within `ε` exactly when `2⁻¹ ≤ ε`. -/
theorem fairCoin_pure_true_iff (ε : ℝ≥0∞) :
    CoupledWithin fairCoin (PMF.pure true) ε ↔ 2⁻¹ ≤ ε := by
  rw [coupledWithin_iff]
  constructor
  · rintro ⟨r, h₁, h₂, hr⟩
    -- On the support of `r` the second coordinate is `true`.
    have hsnd : ∀ x ∈ r.support, x.2 = true := fun x hx => by
      have hx₂ : x.2 ∈ (r.map Prod.snd).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨x, hx, rfl⟩
      rwa [h₂, PMF.mem_support_pure_iff] at hx₂
    -- So the coordinates differ exactly where the first one is `false`.
    have hset : {x : Bool × Bool | x.1 ≠ x.2} ∩ r.support =
        Prod.fst ⁻¹' {false} ∩ r.support := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hne, hx⟩
        rw [hsnd x hx] at hne
        exact ⟨by simpa using hne, hx⟩
      · rintro ⟨hfalse, hx⟩
        rw [hfalse, hsnd x hx]
        exact ⟨Bool.false_ne_true, hx⟩
    rwa [r.toOuterMeasure_apply_eq_of_inter_support_eq hset, ← PMF.toOuterMeasure_map_apply, h₁,
      PMF.toOuterMeasure_apply_singleton, fairCoin_apply] at hr
  · intro hε
    refine ⟨fairCoin.map fun b => (b, true), ?_, ?_, ?_⟩
    · rw [PMF.map_comp]
      exact PMF.map_id fairCoin
    · rw [PMF.map_comp]
      exact PMF.map_const fairCoin true
    · have hpre : (fun b => (b, true)) ⁻¹' {x : Bool × Bool | x.1 ≠ x.2} = {false} := by
        ext b
        cases b <;> simp
      rw [PMF.toOuterMeasure_map_apply, hpre, PMF.toOuterMeasure_apply_singleton, fairCoin_apply]
      exact hε

/-- The fair coin and the point mass at `true` differ, so they are not coupled within `0`. -/
example : ¬ CoupledWithin fairCoin (PMF.pure true) 0 := by
  rw [fairCoin_pure_true_iff]
  simp

example : fairCoin ≠ PMF.pure true := fun h => by
  have hfalse := congrArg (fun p : PMF Bool => p false) h
  simp [fairCoin_apply] at hfalse

example : CoupledWithin (PMF.pure true) fairCoin 2⁻¹ :=
  ((fairCoin_pure_true_iff 2⁻¹).mpr le_rfl).symm

/-- Forgetting the outcome merges everything: the images are equal and coupled within `0`, while
`CoupledWithin.map` transports the bound `2⁻¹`. -/
example : CoupledWithin (fairCoin.map fun _ => ()) ((PMF.pure true).map fun _ => ()) 2⁻¹ :=
  ((fairCoin_pure_true_iff 2⁻¹).mpr le_rfl).map fun _ => ()

example : CoupledWithin (fairCoin.map fun _ => ()) ((PMF.pure true).map fun _ => ()) 0 :=
  coupledWithin_zero_iff.mpr
    ((PMF.map_const fairCoin ()).trans (PMF.pure_map (fun _ => ()) true).symm)

end MathlibExtTest.Probability.ApproximateCoupling
