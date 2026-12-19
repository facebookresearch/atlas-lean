/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.ParallelMaps.Space
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-!
# A collar of the attached target
-/

@[expose] public noncomputable section
open Set Topology
open scoped unitInterval
namespace HomotopyCoequalizer
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y))

def wing (t : I) := (t : ℝ) < 1/3 ∨ 2/3 < (t : ℝ)
def U : Set (Space f g) := {z | match z with
  | .base _ => True
  | .middle q => wing q.1.val}
abbrev V := range (inside f g)

lemma wing_zero : wing 0 := Or.inl (by norm_num)
lemma wing_one : wing 1 := Or.inr (by norm_num)
lemma tube_U (t : I) (x : X) : tube f g (t,x) ∈ U f g ↔ wing t := by
  by_cases l : t = 0
  · subst t; simpa [tube, attach, U] using (iff_of_true True.intro wing_zero)
  by_cases r : t = 1
  · subst t; simpa [tube, attach, U] using (iff_of_true True.intro wing_one)
  change cylinderFn f g (t,x) ∈ U f g ↔ _; simp [cylinderFn, l,r,U]

lemma open_U : IsOpen (U f g) := by
  rw [← (quotient f g).isOpen_preimage, isOpen_sum_iff]
  refine ⟨isOpen_univ, ?_⟩
  have e : Sum.inr ⁻¹' (attach f g ⁻¹' U f g) = {q : I × X | wing q.1} :=
    Set.ext fun q => tube_U f g q.1 q.2
  rw [e]; exact (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).union
    (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))

lemma covers : ∀ z : Space f g, z ∈ U f g ∪ V f g := by
  rintro (y | q); exacts [Or.inl trivial, Or.inr ⟨q,rfl⟩]

private def pinch (t : I) : I := Set.projIcc 0 1 zero_le_one (3*(t:ℝ)-1)
private lemma pinch_lo {t : I} (h : (t : ℝ) < 1 / 3) : pinch t = 0 :=
  Set.projIcc_of_le_left _ (by linarith)
private lemma pinch_hi {t : I} (h : 2 / 3 < (t : ℝ)) : pinch t = 1 :=
  Set.projIcc_of_right_le _ (by linarith)
private def slide (s t : I) := Icc.convexComb t (pinch t) s
private lemma slide_cts : Continuous fun z : I × I => slide z.1 z.2 := by
  have h : Continuous pinch := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  exact Icc.continuous_convexComb_prod.comp (continuous_snd.prodMk
    ((h.comp continuous_snd).prodMk continuous_fst))

private def deformFn (s : I) : Space f g → Space f g
  | .base y => .base y
  | .middle z => tube f g (slide s z.1.val,z.2)

private lemma deform_tube (s t : I) (x : X) : deformFn f g s (tube f g (t,x)) =
    tube f g (slide s t,x) := by
  by_cases h : t = 0
  · subst t; simp [deformFn, tube, attach, slide, pinch_lo (t := 0) (by norm_num)]
  by_cases h' : t = 1
  · subst t; simp [deformFn, tube, attach, slide, pinch_hi (t := 1) (by norm_num)]
  change deformFn f g s (cylinderFn f g (t,x)) = _; simp [cylinderFn,h,h',deformFn]

private lemma deform_cts : Continuous fun z : I × Space f g => deformFn f g z.1 z.2 := by
  apply (quotient f g).continuous_lift_prod_right
  have a : Continuous (fun q : I × Y => incl f g q.2) := (incl f g).continuous.comp continuous_snd
  have b : Continuous (fun q : I × (I × X) => tube f g (slide q.1 q.2.1,q.2.2)) :=
    (tube f g).continuous.comp ((slide_cts.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
      continuous_snd.snd)
  convert (a.sumElim b).comp Homeomorph.prodSumDistrib.continuous using 1
  funext ⟨s,y⟩; cases y with | inl y => rfl | inr q => exact deform_tube f g s q.1 q.2

private lemma stays (s : I) (z : U f g) : deformFn f g s z.val ∈ U f g := by
  obtain ⟨y | q,h⟩ := z
  · trivial
  change wing q.1.val at h
  change tube f g (slide s q.1.val,q.2) ∈ U f g; rw [tube_U]; rcases h with h|h
  · apply Or.inl; unfold slide; rw [pinch_lo h]
    exact lt_of_le_of_lt (by simpa [Icc.coe_convexComb] using
      (show (1-(s:ℝ))*(q.1.val:ℝ) ≤ (q.1.val:ℝ) by nlinarith [q.1.val.property.1,s.property.1])) h
  · apply Or.inr; unfold slide; rw [pinch_hi h, Icc.coe_convexComb]
    change 2 / 3 < (1 - (s:ℝ)) * (q.1.val:ℝ) + (s:ℝ) * 1
    nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr q.1.val.property.2)]

def targetSection : C(Y,U f g) := ⟨fun y => ⟨incl f g y,trivial⟩,(incl f g).continuous.subtype_mk _⟩
private def collapseFn : U f g → Y
  | ⟨.base y,_⟩ => y
  | ⟨.middle q,_⟩ => if (q.1.val : ℝ) < 1/3 then f q.2 else g q.2

private lemma collapse_rule (z : U f g) : incl f g (collapseFn f g z) = deformFn f g 1 z.val := by
  obtain ⟨y | q,h⟩ := z
  · rfl
  change incl f g (if _ then _ else _) = tube f g (slide 1 q.1.val,q.2)
  change wing q.1.val at h
  rw [slide, Icc.convexComb_one]; rcases h with h|h
  · rw [ite_eq_left h, pinch_lo h]; exact (start ..).symm
  · rw [ite_eq_right (by linarith : ¬(q.1.val:ℝ) < 1/3), pinch_hi h]; exact (finish ..).symm

@[no_expose] def collapse : C(U f g, Y) :=
  ⟨collapseFn f g, (base_closed f g).isEmbedding.continuous_iff.mpr
  ((deform_cts f g).comp (continuous_const.prodMk continuous_subtype_val) |>.congr
    (fun z => (collapse_rule f g z).symm))⟩

/-- **The end collars retract onto the target of the two attachments.** The union of the
target with the first and last open thirds of the attached cylinder has the homotopy type
of the target. On the first collar its retraction uses the first map and on the last it uses
the second. The inclusion of the target is the inverse up to homotopy.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the glued cylinder. The
explicit open-cover deformation is derived here. -/
@[no_expose] def collarEquiv : ContinuousMap.HomotopyEquiv (U f g) Y where
  toFun := collapse f g
  invFun := targetSection f g
  right_inv := ContinuousMap.Homotopic.refl _
  left_inv := by
    apply ContinuousMap.Homotopic.symm; constructor
    refine { toFun := fun z => ⟨deformFn f g z.1 z.2.val, stays f g z.1 z.2⟩,
             continuous_toFun := ((deform_cts f g).comp
               (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _,
             map_zero_left := ?_, map_one_left := ?_ }
    · rintro ⟨y|q,h⟩
      · rfl
      · apply Subtype.ext; change tube f g (slide 0 q.1.val,q.2) = _
        rw [slide,Icc.convexComb_zero]; exact interiorPt ..
    · intro z; exact Subtype.ext (collapse_rule f g z).symm

lemma collar_inv (y : Y) : (collarEquiv f g).invFun y = targetSection f g y := by rw [collarEquiv]
private lemma collapse_middle (q : J × X) (h : wing q.1.val) :
    collapse f g ⟨Space.middle q,h⟩ = if (q.1.val:ℝ) < 1/3 then f q.2 else g q.2 := rfl

lemma collar_middle (q : J × X) (h : wing q.1.val) :
    (collarEquiv f g).toFun ⟨Space.middle q,h⟩ = if (q.1.val:ℝ) < 1/3 then f q.2 else g q.2 := by
  rw [collarEquiv]; exact collapse_middle ..

end HomotopyCoequalizer
