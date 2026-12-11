/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.FundamentalGroupoid.DirectedUnion
import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

open FundamentalGroup.DirectedUnion Set

noncomputable section
namespace DirectedUnionTest

-- The whole complex plane is contractible but the initial stage is a circle. Ambient
-- evaluation detects equality later, not equality at the original stage.
private def filling : ℕ → Set ℂ
  | 0 => Metric.sphere 0 1
  | _ + 1 => univ

private lemma fill_mono : Monotone filling := by
  intro i j h; cases j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Subset.rfl
  | succ _ => exact subset_univ _

private lemma base_fill (i : ℕ) : (1 : ℂ) ∈ filling i := by cases i <;> simp [filling]

example : ∃ a : At filling 1 base_fill 0, a ≠ 1 ∧ ambient filling 1 base_fill 0 a = 1 ∧
    ∃ k, ∃ hk : 0 ≤ k, 0 < k ∧ step filling fill_mono 1 base_fill 0 k hk a = 1 := by
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let y : Circle := 1
  let E : At filling 1 base_fill 0 ≃* Multiplicative ℤ :=
    (FundamentalGroup.mulEquivOfHomeomorphAt e.symm y (e.symm y) rfl).trans
      (AddCircle.windingNumberIso _)
  let a := E.symm (Multiplicative.ofAdd (4 : ℤ))
  have ha : a ≠ 1 := by
    intro h; have hh := congrArg E h
    change E (E.symm _) = E 1 at hh
    rw [E.apply_symm_apply, E.map_one] at hh
    exact (by decide : (4 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd hh)
  have cap (K : Set ℂ) (_ : IsCompact K) : ∃ i, K ⊆ filling i := ⟨1, subset_univ _⟩
  have he : ambient filling 1 base_fill 0 a = ambient filling 1 base_fill 0 1 :=
    Subsingleton.elim ..
  obtain ⟨k, hk, _, h⟩ := (eq_iff_eventually filling fill_mono 1 base_fill cap a 1).mp he
  rw [map_one] at h he
  refine ⟨a, ha, he, k, hk, ?_, h⟩
  by_contra! hz
  obtain rfl : k = 0 := by omega
  have e := DirectedSystem.map_self (f := (step filling fill_mono 1 base_fill · · ·)) a
  exact ha (e.symm.trans h)

private abbrev T := AddCircle (1 : ℝ)
private def band (n : ℕ) : Set (T × ℝ) := {z | |z.2| < n + 1}
private lemma band_mono : Monotone band := by
  intro i j h z hz
  change |z.2| < (i : ℝ) + 1 at hz
  change |z.2| < (j : ℝ) + 1
  have hh : (i : ℝ) ≤ j := Nat.cast_le.mpr h
  linarith
private lemma band_open (i : ℕ) : IsOpen (band i) := isOpen_lt continuous_snd.abs continuous_const
private lemma band_cover : ⋃ i, band i = univ := by
  rw [iUnion_eq_univ_iff]; intro z; obtain ⟨n, h⟩ := exists_nat_gt |z.2|
  exact ⟨n, by change |z.2| < (n : ℝ) + 1; linarith⟩
private lemma base_band (i : ℕ) : (0 : T × ℝ) ∈ band i := by simp [band]; positivity

-- An open exhaustion with no final band. A loop of three turns survives in the limit;
-- projecting its actual ambient image onto the circle recovers the same three turns.
example : ∃ i, ∃ a : At band 0 base_band i, AddCircle.windingNumber
    (FundamentalGroup.map ContinuousMap.fst (0 : T × ℝ)
      (openLimitIso band band_mono 0 base_band band_open band_cover ⟦⟨i, a⟩⟧)) = 3 := by
  let p := (AddCircle.zsmulLoop 1 0 3).prod (Path.refl (0 : ℝ))
  let z : FundamentalGroup (T × ℝ) 0 := .fromPath (.mk p)
  let e := openLimitIso band band_mono 0 base_band band_open band_cover
  obtain ⟨w, hw⟩ := e.surjective z
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk _ w
  refine ⟨i, a, ?_⟩
  change AddCircle.windingNumber (FundamentalGroup.map ContinuousMap.fst _ (e _)) = _
  rw [hw]
  exact AddCircle.windingNumber_zsmulLoop 0 3

end DirectedUnionTest
