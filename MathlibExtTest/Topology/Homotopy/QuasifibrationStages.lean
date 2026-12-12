/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.QuasifibrationStages
import MathlibExt.Topology.Homotopy.SerreFibration
import Mathlib.Topology.Order.IntermediateValue

/-! # Compact containment and the distinction from path lifting -/

noncomputable section
open Set ContinuousMap Topology Function
open scoped unitInterval
namespace QuasifibrationStagesTest

-- This is the interval with its origin separated off as an open and closed point.
private abbrev Split := {z : Bool × I // z.1 = true ↔ z.2 = 0}
private def forget : C(Split, I) := ⟨fun z ↦ z.val.2, continuous_snd.comp continuous_subtype_val⟩
private def width (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
private theorem width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
private def stage (n : ℕ) : Set I := {t | t = 0 ∨ width n ≤ t.val}

-- There is an explicit gap between the origin and the interval arm at each finite stage.
private theorem stage_homeo (n : ℕ) : IsHomeomorph (forget.restrictPreimage (stage n)) := by
  let flag (z : stage n) := if z.val.val ≤ width n / 2 then true else false
  have exactFlag (z : stage n) : flag z = true ↔ z.val = 0 := by
    constructor
    · intro h; change (if _ then true else false) = true at h
      split at h
      · rename_i h; rcases z.2 with e | e
        · exact e
        · linarith [width_pos n]
      · cases h
    · intro h; dsimp [flag]; rw [h]; simp [le_of_lt (half_pos (width_pos n))]
  have flagCont : Continuous flag := by
    apply Continuous.if_le continuous_const continuous_const
      (continuous_subtype_val.comp continuous_subtype_val) continuous_const
    intro z hz; change z.val.val = width n / 2 at hz; exfalso; rcases z.2 with h | h
    · rw [h] at hz; change (0 : ℝ) = _ at hz; linarith [width_pos n]
    · linarith [width_pos n]
  let inverse : stage n → forget ⁻¹' stage n :=
    fun z ↦ ⟨⟨(flag z, z.val), exactFlag z⟩, z.2⟩
  apply isHomeomorph_iff_exists_inverse.mpr
  refine ⟨(forget.restrictPreimage _).continuous, inverse, ?_, fun _ ↦ rfl,
    ((flagCont.prodMk continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  rintro ⟨⟨⟨b, t⟩, h⟩, ht⟩; apply Subtype.ext; apply Subtype.ext
  change (flag ⟨t, ht⟩, t) = (b, t); congr 1
  cases b with
  | false => cases e : flag ⟨t, ht⟩ with
             | false => rfl
             | true => exact (Bool.noConfusion (h.mpr ((exactFlag _).mp e)))
  | true => exact (exactFlag _).mpr (h.mp rfl)

private theorem not_quasi : ¬ forget.IsQuasifibration := by
  intro H
  let x : Split := ⟨(true, 0), by simp⟩
  obtain ⟨y, hy, ⟨γ⟩⟩ := H.1 x 1 ⟨⟨ContinuousMap.id I, rfl, rfl⟩⟩
  let tag : C(Split, Bool) := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtype_val⟩
  have e := (tag.continuous.comp γ.continuous).isConst_of_preconnectedSpace (0 : I) 1
  change tag (γ 0) = tag (γ 1) at e; rw [γ.source, γ.target] at e
  have h0 : forget y = 0 := y.2.mp e.symm
  exact zero_ne_one (h0.symm.trans hy)

example : Monotone stage ∧ (∀ n, IsClosed (stage n)) ∧ (⋃ n, stage n) = univ ∧
    (∀ n, (forget.restrictPreimage (stage n)).IsQuasifibration) ∧ ¬ forget.IsQuasifibration := by
  refine ⟨?_, fun n ↦ isClosed_singleton.union
    (isClosed_le continuous_const continuous_subtype_val),
    eq_univ_of_forall (fun t ↦ ?_), fun n ↦ isQuasifibration_of_isHomeomorph _ (stage_homeo n),
    not_quasi⟩
  · intro n m h t ht; rcases ht with h₀|h₁
    · exact Or.inl h₀
    · apply Or.inr; refine (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_).trans h₁
      exact_mod_cast Nat.add_le_add_right h 1
  · by_cases h : t = 0
    · exact mem_iUnion.mpr ⟨0, Or.inl h⟩
    · obtain ⟨n, hn⟩ :=
        exists_nat_one_div_lt (lt_of_le_of_ne t.2.1 (Ne.symm (unitInterval.coe_ne_zero.mpr h)))
      exact mem_iUnion.mpr ⟨n, Or.inr hn.le⟩

-- The omitted compact set can be the whole base.
example : ¬ ∃ n, (univ : Set I) ⊆ stage n := by
  rintro ⟨n, hn⟩; have hp := width_pos n
  have hu : width n ≤ 1 :=
    (div_le_one (by positivity : (0 : ℝ) < n + 1)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let z : I := ⟨width n / 2, by linarith, by linarith⟩
  rcases hn (mem_univ z) with e | e
  · have h := congrArg Subtype.val e; change width n / 2 = 0 at h; linarith
  · change width n ≤ width n / 2 at e; linarith

-- A proper exhaustion of a noncompact base. The restrictions need not be open maps,
-- and only the inverse images of these specific closed intervals are tested.
example {E : Type*} [TopologicalSpace E] (p : C(E, ℝ))
    (h : ∀ n : ℕ, (p.restrictPreimage (Icc (-(n : ℝ)) n)).IsQuasifibration) :
    p.IsQuasifibration := by
  apply isQuasifibration_of_compact_stages (fun n : ℕ ↦ Icc (-(n : ℝ)) n) _ p h
  intro K hK; obtain ⟨l, hl⟩ := hK.bddBelow; obtain ⟨u, hu⟩ := hK.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge (max (-l) u)
  exact ⟨n, fun x hx ↦ ⟨by linarith [hl hx, le_max_left (-l) u],
    (hu hx).trans ((le_max_right (-l) u).trans hn)⟩⟩


-- The height of a mapping cylinder of a point included in the endpoint of an interval,
-- parametrized by traversing the interval fiber first and the cylinder second.
private def p : C(I, I) := ⟨fun x ↦ ⟨max 0 (2 * x.val - 1), le_max_left ..,
  max_le zero_le_one (by linarith [x.2.2])⟩, by fun_prop⟩
private theorem mono : Monotone p := fun x y h ↦
  show max 0 (2 * x.val - 1) ≤ max 0 (2 * y.val - 1) from
  max_le_max_left _ (by have : x.val ≤ y.val := h; linarith)
private def sec (b : I) : I := ⟨(b.val + 1) / 2, by linarith [b.2.1], by linarith [b.2.2]⟩
private lemma sec_proj (b : I) : p (sec b) = b := by
  apply Subtype.ext; change max 0 (2 * ((b.val + 1) / 2) - 1) = b.val
  rw [show 2 * ((b.val + 1) / 2) - 1 = b.val by ring, max_eq_right b.2.1]
private lemma convex_fiber {x y : I} (e : p x = p y) (t : I) : p (Icc.convexComb x y t) = p x := by
  rcases le_total x y with h | h
  · exact le_antisymm ((mono (Icc.convexComb_le h _)).trans e.ge) (mono (Icc.le_convexComb h _))
  · rw [← Icc.convexComb_symm y x t]
    exact le_antisymm (mono (Icc.convexComb_le h _)) (e.le.trans (mono (Icc.le_convexComb h _)))

private theorem plateau_quasi : p.IsQuasifibration := by
  apply (isQuasifibration_iff_isNConnectedPair p _).mpr
  · intro b n; constructor
    · intro x; exact ⟨⟨sec b, sec_proj b⟩,
        ⟨⟨⟨Icc.convexComb (sec b) x, Icc.continuous_convexComb ..⟩,
        Icc.convexComb_zero .., Icc.convexComb_one ..⟩⟩⟩
    · intro k hk s f hf
      exact ⟨{ toFun := fun z ↦ Icc.convexComb (f z.2) (f s) z.1
               continuous_toFun := Icc.continuous_convexComb_prod.comp
                 ((f.continuous.comp continuous_snd).prodMk
                   (continuous_const.prodMk continuous_fst))
               map_zero_left := fun _ ↦ Icc.convexComb_zero ..
               map_one_left := fun _ ↦ Icc.convexComb_one ..
               prop' := fun t ↦ ⟨fun z hz ↦ (convex_fiber ((hf hz : p (f z) = b).trans
                 (hf s.2 : p (f s) = b).symm) t).trans (hf hz), Icc.convexComb_eq ..⟩ }⟩
  · intro b; exact ⟨{ toFun := fun z ↦ Icc.convexComb z.2 b z.1
                      continuous_toFun := Icc.continuous_convexComb_prod.comp
                        (continuous_snd.prodMk (continuous_const.prodMk continuous_fst))
                      map_zero_left := fun _ ↦ Icc.convexComb_zero ..
                      map_one_left := fun _ ↦ Icc.convexComb_one ..
                      prop' := fun t x hx ↦ by
                        obtain rfl : x = b := hx; exact Icc.convexComb_eq .. }⟩

-- The identity path of the base cannot lift from the left end of the collapsed interval.
private theorem not_path_lift : ¬ ∃ L : C(I, I), L 0 = 0 ∧ ∀ t, p (L t) = t := by
  rintro ⟨L, h₀, hl⟩
  have h₁ := congrArg Subtype.val (hl 1)
  change max 0 (2 * (L 1).val - 1) = 1 at h₁
  have hu : (1 / 2 : ℝ) ≤ (L 1).val := by
    rcases max_cases 0 (2 * (L 1).val - 1) with h | h <;> linarith [h.1]
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 (continuous_subtype_val.comp L.continuous)
    (show (1 / 2 : ℝ) ∈ Icc (L 0).val (L 1).val from ⟨by rw [h₀]; norm_num, hu⟩)
  change (L t).val = 1 / 2 at ht
  have e : t = 0 := by
    apply Subtype.ext; rw [← hl t]; change max 0 (2 * (L t).val - 1) = 0; rw [ht]; norm_num
  rw [e, h₀] at ht; norm_num at ht

example : p.IsQuasifibration ∧ ¬ p.IsSerreFibration := by
  refine ⟨plateau_quasi, fun hp ↦ not_path_lift ?_⟩
  exact hp.exists_path_lift (ContinuousMap.id I) 0 (by apply Subtype.ext; norm_num [p])

end QuasifibrationStagesTest
