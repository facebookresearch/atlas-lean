/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.MappingCylinderNeighborhood
import Mathlib.Topology.Order.ProjIcc

/-! # Two arms attached at the origin with independently moving exterior data -/

noncomputable section
open Set Topology ContinuousMap MappingCylinder
open scoped unitInterval
namespace CylinderNeighborhoodTest
private abbrev f : C(Bool, Unit) := .const _ ()
private abbrev M := MappingCylinder f
private def arm : C(Bool × I, ℝ) :=
  ⟨fun z ↦ (if z.1 then (1 : ℝ) else -1) * (1 - z.2.val),
    ((continuous_of_discreteTopology : Continuous fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
      continuous_fst).mul (continuous_const.sub (continuous_subtype_val.comp continuous_snd))⟩
private def j : C(M, ℝ) := ⟨Quot.lift (Sum.elim arm (fun _ ↦ 0)) (by
  rintro _ _ ⟨b, rfl, rfl⟩; simp [arm]),
  continuous_quot_lift _ (arm.continuous.sumElim continuous_const)⟩
private lemma arm_left (s : I) : j (cylinder f (false, s)) = s.val - 1 := by
  change (if false then (1 : ℝ) else -1) * (1 - s.val) = _; simp
private lemma arm_right (s : I) : j (cylinder f (true, s)) = 1 - s.val := by
  change (if true then (1 : ℝ) else -1) * _ = _; simp
private def clip (v : ℝ) : I := projIcc 0 1 zero_le_one v
private theorem clip_val (s : I) : clip s.val = s := projIcc_val zero_le_one s
private def back : C(ℝ, M) := ⟨fun v ↦ if v ≤ 0 then cylinder f (false, clip (1 + v))
  else cylinder f (true, clip (1 - v)), by
    apply Continuous.if_le
    · apply (cylinder f).continuous.comp; apply continuous_const.prodMk
      exact (continuous_projIcc (h := zero_le_one)).comp (continuous_const.add continuous_id)
    · apply (cylinder f).continuous.comp; apply continuous_const.prodMk
      exact (continuous_projIcc (h := zero_le_one)).comp (continuous_const.sub continuous_id)
    · exact continuous_id
    · exact continuous_const
    · intro v hv; change v = 0 at hv; rw [hv, add_zero, sub_zero, show clip 1 = 1 from clip_val 1]
      simp [cylinder_one]⟩
private theorem leftInv : Function.LeftInverse back j := by
  rintro ⟨⟨b, s⟩ | y⟩
  · change back (j (cylinder f (b, s))) = _; cases b
    · rw [arm_left]; change (if s.val - 1 ≤ 0 then _ else _) = _
      rw [ite_eq_left (sub_nonpos.mpr s.2.2), show 1 + (s.val - 1) = s.val by ring, clip_val]; rfl
    · rw [arm_right]; by_cases hs : s = 1
      · subst s; change back (1 - (1 : ℝ)) = cylinder f (true, 1)
        simp [back, show clip 1 = 1 from clip_val 1]
      · change (if 1 - s.val ≤ 0 then _ else _) = _
        have h : s.val < 1 := lt_of_le_of_ne s.2.2 (fun e ↦ hs (Subtype.ext e))
        rw [ite_eq_right (by linarith),
          show 1 - (1 - s.val) = s.val by ring, clip_val]; rfl
  · cases y; change back 0 = target f (); simp [back, show clip 1 = 1 from clip_val 1]
private theorem image_j : range j = Icc (-1) 1 := by
  ext v; constructor
  · rintro ⟨⟨⟨b, s⟩ | y⟩, rfl⟩
    · change j (cylinder f (b, s)) ∈ _; cases b <;> first | rw [arm_left] | rw [arm_right]
      all_goals exact ⟨by linarith [s.2.1, s.2.2], by linarith [s.2.1, s.2.2]⟩
    · change (0 : ℝ) ∈ Icc (-1) 1; norm_num
  · rintro ⟨hl, hr⟩; by_cases h : v ≤ 0
    · let s : I := ⟨1 + v, by linarith, by linarith⟩
      exact ⟨cylinder f (false, s), (arm_left s).trans (by dsimp [s]; ring)⟩
    · let s : I := ⟨1 - v, by linarith, by linarith⟩
      exact ⟨cylinder f (true, s), (arm_right s).trans (by dsimp [s]; ring)⟩
private theorem cut : range j \ range (j.comp (source f)) = Ioo (-1) 1 := by
  have h : range (j.comp (source f)) = ({-1, 1} : Set ℝ) := by
    ext v; constructor
    · rintro ⟨b, rfl⟩; change j (cylinder f (b, 0)) ∈ _; cases b <;> simp [arm_left, arm_right]
    · rintro (rfl | e)
      · exact ⟨false, by change j (cylinder f (false, 0)) = -1; simp [arm_left]⟩
      · obtain rfl : v = 1 := e
        exact ⟨true, by change j (cylinder f (true, 0)) = 1; simp [arm_right]⟩
  rw [image_j, h]; ext v
  simp only [mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff, mem_Ioo]; grind

-- The marked target at zero moves twice as fast as time; at both seams and everywhere
-- beyond them the prescribed exterior moves one unit in the opposite direction.
example : ∃ H : C(I × ℝ, ℝ), (∀ x, H (0, x) = x) ∧ (∀ t, H (t, 0) = 2 * t.val) ∧
    ∀ t x, x ≤ -1 ∨ 1 ≤ x → H (t, x) = x - t.val := by
  have hj : IsClosedEmbedding j := ⟨leftInv.isEmbedding back.continuous j.continuous,
    image_j ▸ isClosed_Icc⟩
  let U := range j \ range (j.comp (source f))
  let h : C(I × Unit, ℝ) := ⟨fun z ↦ 2 * z.1.val, by fun_prop⟩
  let k : C(I × ↥(Uᶜ : Set ℝ), ℝ) := ⟨fun z ↦ z.2.val - z.1.val, by fun_prop⟩
  obtain ⟨G, hi, hc, he⟩ := extends_neighborhood f j hj (cut ▸ isOpen_Ioo) (ContinuousMap.id ℝ) h k
    (fun _ ↦ by change 2 * (0 : ℝ) = 0; ring) (fun _ ↦ by simp [k])
  refine ⟨G, hi, fun t ↦ hc t (), fun t x hx ↦ he t ⟨x, ?_⟩⟩
  change x ∉ range j \ range (j.comp (source f)); rw [cut]
  intro ⟨hl, hr⟩; rcases hx with h | h <;> linarith

-- Homotopy extension does not give a retraction to the whole two-point free end.
example : ¬ ∃ r : C(M, Bool), r.comp (source f) = ContinuousMap.id Bool := by
  intro h; obtain ⟨g, ⟨G⟩⟩ := (source_retract_iff f).mp h
  have atEnd (b : Bool) : g () = b := by
    let v := G.toContinuousMap.comp ((ContinuousMap.id I).prodMk (.const _ b))
    exact (G.apply_zero b).symm.trans ((v.continuous.isConst_of_preconnectedSpace 0 1).trans
      (G.apply_one b))
  exact Bool.noConfusion ((atEnd false).symm.trans (atEnd true))

-- A strict retraction can exist without a deformation retraction: the other
-- component of the target cannot be reached by a path from the attachment.
example : let a : C(Unit, Bool) := .const _ false
    (∃ r : C(MappingCylinder a, Unit), r.comp (source a) = ContinuousMap.id _) ∧
    ¬ ∃ e : HomotopyEquiv Unit (MappingCylinder a), e.toFun = source a := by
  intro a; constructor
  · exact (source_retract_iff a).mpr ⟨.const _ (), Homotopic.refl _⟩
  · intro h; obtain ⟨e, he⟩ := (source_equivalence_iff a).mp h
    obtain ⟨H⟩ := e.right_inv
    let v := H.toContinuousMap.comp ((ContinuousMap.id I).prodMk (.const _ true))
    have eq := (H.apply_zero true).symm.trans
      ((v.continuous.isConst_of_preconnectedSpace 0 1).trans (H.apply_one true))
    change e.toFun (e.invFun true) = true at eq; rw [he] at eq; exact Bool.noConfusion eq

end CylinderNeighborhoodTest
