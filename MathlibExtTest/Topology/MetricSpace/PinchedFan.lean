/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.FanCompletion
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Set Filter Function Topology Metric UniformSpace PinchedFan
open scoped ENNReal

namespace PinchedFanTest

private noncomputable def label (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
local notation "labelsₙ" => range label
local notation "C" => Completion (axes labelsₙ (Ico 0 1))
private lemma labels : labelsₙ ⊆ Icc 0 1 := by
  rintro _ ⟨n, rfl⟩; dsimp [label]; constructor
  · positivity
  · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
private lemma inj : Injective label := by
  intro i j h; change 1 / ((i:ℝ)+1) = 1 / ((j:ℝ)+1) at h
  simp only [one_div, inv_inj, add_left_inj] at h; exact_mod_cast h
private lemma zero_out : 0 ∉ labelsₙ := by
  rintro ⟨n, e⟩; exact (show 0 < label n by dsimp [label]; positivity).ne' e
private lemma zero_cl : (0:ℝ) ∈ closure labelsₙ :=
  mem_closure_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    (Eventually.of_forall fun n ↦ mem_range_self (f := label) n)

-- The lower missing label gives a limit point strictly between the two pinch heights.
-- Test the *actual* completion via the marked isometry, counting the lifts of the origin
-- in its metric. A different point of the planar closure has no lift at all.
example : ∃ g : C → ℝ × ℝ, LipschitzWith 1 g ∧
    (∃ e : ℕ ≃ {x : C // g x = (0, 0)}, ∀ n m, n ≠ m → dist (e n).val (e m).val = 1) ∧
    ((1/2, 0) : ℝ × ℝ) ∈ closure (image2 arm labelsₙ (Ioc 0 1)) ∧
    ((1/2, 0) : ℝ × ℝ) ∉ range g ∧ ¬ CompactSpace C := by
  classical
  obtain ⟨iso, _⟩ := completion_model labelsₙ
  let g := draw ∘ iso
  obtain ⟨lip, _, _, _, ran, cl, _⟩ := comparison labels
  obtain ⟨_, ⟨ends, _, dist_one⟩, compact⟩ := PinchedFan.ends labelsₙ
  let back : {x : axes labelsₙ (Icc 0 1) // draw x = (0, 0)} ≃ {x : C // g x = (0, 0)} :=
    { toFun := fun x ↦ ⟨iso.symm x.val, by simpa [g] using x.prop⟩
      invFun := fun x ↦ ⟨iso x.val, x.prop⟩
      left_inv := fun _ ↦ Subtype.ext (iso.apply_symm_apply _)
      right_inv := fun _ ↦ Subtype.ext (iso.symm_apply_apply _) }
  let ix := Equiv.ofInjective label inj
  refine ⟨g, by simpa only [one_mul] using lip.comp iso.isometry.lipschitzWith,
    ⟨(ix.trans ends).trans back, fun i j ne ↦ ?_⟩, ?_, ?_, ?_⟩
  · change dist (iso.symm (ends (ix i)).val) (iso.symm (ends (ix j)).val) = 1
    rw [iso.symm.isometry.dist_eq]; exact dist_one _ _ (fun e ↦ ne (ix.injective e))
  · rw [cl]; exact ⟨0, zero_cl, 1/2, by constructor <;> norm_num, by simp [arm]⟩
  · rintro ⟨x, e⟩; have m : g x ∈ image2 arm labelsₙ (Icc 0 1) := ran ▸ mem_range_self (iso x)
    rw [e] at m; obtain ⟨a, ha, t, ht, eq⟩ := m
    have time : t = 1/2 := congrArg Prod.fst eq; subst t
    have y := congrArg Prod.snd eq; change a * min (1/2:ℝ) (1-1/2) = 0 at y
    norm_num at y; exact zero_out (y ▸ ha)
  · intro h; exact (infinite_range_iff inj).mpr inferInstance (compact.mp h)

-- Two arms at height 1/4: the witnessed inner diameter is 3/4, not the sum 3/2
-- of the two distances along the arms to the retained tip. Finite labels fill the
-- ordinary closure even though the missing planar origin has two different lifts.
example : let T : Set ℝ := {0, 1}
    IsLeast {d | ∃ K ⊆ image2 arm T (Ioc 0 1), IsPreconnected K ∧ arm 0 (1/4) ∈ K ∧
      arm 1 (1/4) ∈ K ∧ diam K = d} (3/4) ∧
    range (draw (D := T)) = closure (image2 arm T (Ioc 0 1)) ∧
      CompactSpace (Completion (axes T (Ico 0 1))) := by
  let T : Set ℝ := {0, 1}; have fin : T.Finite := (finite_singleton 1).insert 0
  have sub : T ⊆ Icc 0 1 := by rintro a (rfl | h) <;> simp_all [T]
  have h := least_diameter sub fin.countable.isTotallyDisconnected (a := 0) (b := 1)
    (by simp [T]) (by simp [T]) (t := 1/4) (s := 1/4) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  exact ⟨by convert h using 1; norm_num, (comparison sub).2.2.2.2.2.2.mpr fin.isClosed,
    (ends T).2.2.mpr fin⟩

-- For the countably many labels the spike norm really is the inner diameter of planar
-- connected sets. The empty label family does not introduce a spurious endpoint.
example (a b : labelsₙ) {t s : ℝ} (ht : t ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1) :
    IsLeast {d | ∃ K ⊆ image2 arm labelsₙ (Ioc 0 1), IsPreconnected K ∧ arm a t ∈ K ∧
      arm b s ∈ K ∧ diam K = d}
      (dist (lp.single (E := fun _ : labelsₙ ↦ ℝ) ∞ a (1-t)) (lp.single ∞ b (1-s))) :=
  spike_metric labels (countable_range label).isTotallyDisconnected a b ht hs

example : IsEmpty (Completion (axes (∅ : Set ℝ) (Ico 0 1))) := by
  obtain ⟨e, _⟩ := completion_model (∅ : Set ℝ)
  exact ⟨fun x ↦ (e x).prop.choose.prop⟩

-- On two labels exactly two points, at distance one, lie over the missing origin.
example : let T : Set ℝ := {0, 1}
    ∃ x y : axes T (Icc 0 1), draw ⁻¹' {((0, 0) : ℝ × ℝ)} = {x, y} ∧ dist x y = 1 := by
  let T : Set ℝ := {0, 1}
  let a : T := ⟨0, by simp [T]⟩; let b : T := ⟨1, by simp [T]⟩
  obtain ⟨_, ⟨e, _, apart⟩, _⟩ := ends T
  refine ⟨(e a).val, (e b).val, ?_, apart a b (fun h ↦ zero_ne_one (congrArg Subtype.val h))⟩
  ext v; constructor
  · intro h; obtain ⟨i, ei⟩ := e.surjective (⟨v, h⟩ : {w : axes T (Icc 0 1) // draw w = (0, 0)})
    rcases i.prop with h₀ | h₁
    · left; exact (congrArg Subtype.val ei).symm.trans
        (congrArg (fun j ↦ (e j).val) (Subtype.ext h₀ : i = a))
    · right; exact (congrArg Subtype.val ei).symm.trans
        (congrArg (fun j ↦ (e j).val) (Subtype.ext h₁ : i = b))
  · rintro (rfl | h)
    · exact (e a).prop
    · exact (show v = (e b).val from h) ▸ (e b).prop

-- Total disconnectedness cannot be dropped from the diameter computation. At height
-- 1/4 with the full interval of labels, the horizontal cross-section connects the two
-- extreme arms with diameter at most 1/4, strictly below the two-arm value 3/4.
example : let T := Icc (0:ℝ) 1
    ∃ K ⊆ image2 arm T (Ioc 0 1), IsPreconnected K ∧ arm 0 (1/4) ∈ K ∧ arm 1 (1/4) ∈ K ∧
      diam K < 3/4 := by
  let T := Icc (0:ℝ) 1; let f (a : ℝ) := arm a (1/4)
  have cont : Continuous f := by unfold f arm; fun_prop
  refine ⟨f '' T,?_,isPreconnected_Icc.image f cont.continuousOn,mem_image_of_mem _ ⟨le_rfl,zero_le_one⟩,
    mem_image_of_mem _ ⟨zero_le_one, le_rfl⟩, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, 1/4, by constructor <;> norm_num, rfl⟩
  · apply lt_of_le_of_lt (b := (1/4:ℝ)) _ (by norm_num)
    apply diam_le_of_forall_dist_le (by norm_num); rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [Prod.dist_eq, max_le_iff]; change dist (1/4:ℝ) (1/4) ≤ _ ∧ _
    refine ⟨by norm_num, ?_⟩; change |i * min (1/4:ℝ) (1-1/4) - j * min (1/4:ℝ) (1-1/4)| ≤ _
    norm_num; rw [abs_le]; constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

end PinchedFanTest
