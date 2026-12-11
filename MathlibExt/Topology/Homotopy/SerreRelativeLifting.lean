/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.SerreFibration
public import Mathlib.Topology.CWComplex.Abstract.Basic
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting

/-!
# Relative disk lifting for Serre fibrations

Disk homotopy lifting allows simultaneous prescriptions on the initial disk and its entire
boundary cylinder. The geometric construction samples an ordinary disk lift at a varying
time which is exactly zero on that union; no regularity or uniqueness of lifts is needed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.2,
  Theorem 4.41 and proof, p. 376. Page numbers here are those of that edition.
-/

public noncomputable section

open Set Metric ContinuousMap Topology
open scoped unitInterval

namespace ContinuousMap.IsSerreFibration

namespace DiskRay

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "D" => Subtype (Membership.mem (closedBall (0 : V) 1))
local notation "horn" =>
  (Set.ofPred fun z : I × D ↦ Prod.fst z = 0 ∨ ‖Subtype.val (Prod.snd z)‖ = 1)

-- The ray through (t, x) from (2, 0) meets the top at y=x/(2-t).
private def width (t : I) : ℝ := 2 - (t : ℝ)
private theorem width_ge (t : I) : 1 ≤ width t := by dsimp [width]; linarith [t.2.2]
private theorem width_pos (t : I) : 0 < width t := zero_lt_one.trans_le (width_ge t)
private def top : C(I × D, D) :=
  ⟨fun z ↦ ⟨(width z.1)⁻¹ • z.2.val, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (width_pos _))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (width_ge _))).trans
        (mem_closedBall_zero_iff.mp z.2.2))⟩,
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).inv₀
      (fun z ↦ (width_pos z.1).ne')).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

-- A ray starts on the bottom if its top radius is at most 1/2, and on the side otherwise.
private def scale (x : D) : ℝ := max (1 / 2) ‖x.val‖
omit [NormedSpace ℝ V] in
private theorem scale_pos (x : D) : 0 < scale x := half_pos zero_lt_one |>.trans_le (le_max_left ..)
omit [NormedSpace ℝ V] in
private theorem scale_le (x : D) : scale x ≤ 1 :=
  max_le (by norm_num) (mem_closedBall_zero_iff.mp x.2)
omit [NormedSpace ℝ V] in
private theorem start_mem (x : D) : 2 - (scale x)⁻¹ ∈ unitInterval := by
  constructor
  · apply sub_nonneg.mpr
    exact (inv_le_comm₀ (scale_pos x) (by norm_num : (0 : ℝ) < 2)).2
      (by rw [← one_div]; exact le_max_left ..)
  · have hh : 1 ≤ (scale x)⁻¹ := (le_inv_comm₀ zero_lt_one (scale_pos x)).2
        (by simpa using scale_le x)
    linarith
private def start : C(D, I) := ⟨fun x ↦ ⟨_, start_mem x⟩,
  (continuous_const.sub ((continuous_const.max (continuous_norm.comp continuous_subtype_val)).inv₀
    (fun x ↦ (scale_pos x).ne'))).subtype_mk start_mem⟩

private theorem start_le (z : I × D) : start (top z) ≤ z.1 := by
  have hw := width_pos z.1
  have hs : scale (top z) ≤ (width z.1)⁻¹ := by
    apply max_le
    · rw [one_div, inv_le_inv₀ (by norm_num) hw]; dsimp [width]; linarith [z.1.2.1]
    · change ‖(width z.1)⁻¹ • z.2.val‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
      exact mul_le_of_le_one_right (inv_nonneg.mpr hw.le) (mem_closedBall_zero_iff.mp z.2.2)
  have hh := (le_inv_comm₀ (scale_pos (top z)) hw).mp hs
  change 2 - _ ≤ (z.1 : ℝ); dsimp [width] at hh; linarith

private theorem start_eq (z : I × D) (hz : z ∈ horn) : start (top z) = z.1 := by
  rcases hz with h | h
  · apply le_antisymm (start_le z); rw [h]; exact (start (top z)).2.1
  · apply Subtype.ext
    have hs : scale (top z) = (width z.1)⁻¹ := by
      unfold scale; change max _ ‖(width z.1)⁻¹ • z.2.val‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (width_pos _)), h, mul_one]
      apply max_eq_right; rw [one_div, inv_le_inv₀ (by norm_num) (width_pos _)]; dsimp [width]
      linarith [z.1.2.1]
    change 2 - (scale (top z))⁻¹ = _; rw [hs, inv_inv]; dsimp [width]; ring

private def advance : C(I × D, I) := ⟨fun z ↦ ⟨min 1 ((start z.2 : ℝ) + z.1),
    le_min zero_le_one (add_nonneg (start z.2).2.1 z.1.2.1), min_le_left ..⟩, by
    apply Continuous.subtype_mk; fun_prop⟩

private theorem ray_mem (z : I × D) : width (advance z) • z.2.val ∈ closedBall (0 : V) 1 := by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (width_pos _)]
    have hstart : (start z.2 : ℝ) ≤ advance z := le_min (start z.2).2.2
      (le_add_of_nonneg_right z.1.2.1)
    have hw : width (advance z) ≤ (scale z.2)⁻¹ := by
      change 2 - (scale z.2)⁻¹ ≤ _ at hstart; dsimp [width]; linarith
    exact ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (inv_nonneg.mpr (scale_pos z.2).le))).trans
        (le_of_eq (inv_mul_cancel₀ (scale_pos z.2).ne'))
private def ray : C(I × D, I × D) := ⟨fun z ↦ (advance z, ⟨_, ray_mem z⟩),
    advance.continuous.prodMk (((continuous_const.sub (continuous_subtype_val.comp
      advance.continuous)).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk ray_mem)⟩

omit [NormedSpace ℝ V] in
private theorem advance_zero (x : D) : advance (0, x) = start x :=
  Subtype.ext (by change min 1 ((start x : ℝ) + 0) = _; rw [add_zero, min_eq_right (start x).2.2])

private theorem first_mem (x : D) : ray (0, x) ∈ horn := by
  change advance (0, x) = 0 ∨ ‖width (advance (0, x)) • x.val‖ = 1
  rw [advance_zero]; by_cases h : ‖x.val‖ ≤ 1 / 2
  · left; apply Subtype.ext; change 2 - (scale x)⁻¹ = 0; rw [scale, max_eq_left h]; norm_num
  · right; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (width_pos _)]
    change (2 - (2 - (scale x)⁻¹)) * _ = 1
    rw [sub_sub_cancel, scale, max_eq_right (le_of_not_ge h), inv_mul_cancel₀]
    exact ne_of_gt (lt_trans (by norm_num) (lt_of_not_ge h))

private def delay : C(I × D, I) := ⟨fun z ↦ ⟨(z.1 : ℝ) - start (top z),
    sub_nonneg.mpr (start_le z), (sub_le_self _ (start _).2.1).trans z.1.2.2⟩, by
    apply Continuous.subtype_mk; fun_prop⟩

private theorem ray_sample (z : I × D) : ray (delay z, top z) = z := by
  have e : advance (delay z, top z) = z.1 := Subtype.ext (by
    change min 1 ((start (top z) : ℝ) + ((z.1 : ℝ) - start (top z))) = _
    rw [add_sub_cancel, min_eq_right z.1.2.2])
  apply Prod.ext e; apply Subtype.ext
  change width (advance (delay z, top z)) • ((width z.1)⁻¹ • z.2.val) = z.2.val
  rw [e, smul_inv_smul₀ (width_pos _).ne']

-- This is a retract of lifting problems, so even an arbitrary lift of a constant path may
-- move. What fixes the initially prescribed data is sampling that lift at time zero.
private theorem lift {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] (p : C(Y, B))
    (hl : ∀ (g : C(D, Y)) (K : C(I × D, B)), (∀ x, K (0, x) = p (g x)) →
      ∃ L : C(I × D, Y), (∀ x, L (0, x) = g x) ∧ ∀ z, p (L z) = K z)
    (H : C(I × D, B)) (h : C(horn, Y)) (eh : ∀ z : horn, p (h z) = H z.val) :
    ∃ L : C(I × D, Y), (∀ z, p (L z) = H z) ∧ ∀ z : horn, L z.val = h z := by
  let first : C(D, horn) := ⟨fun x ↦ ⟨ray (0, x), first_mem x⟩,
    (ray.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  obtain ⟨L, h₀, hL⟩ := hl (h.comp first) (H.comp ray) (fun x ↦ (eh (first x)).symm)
  refine ⟨L.comp (delay.prodMk top), fun z ↦ (hL _).trans (congrArg H (ray_sample z)), ?_⟩
  intro z; have e : delay z.val = 0 := Subtype.ext (sub_eq_zero.mpr (congrArg Subtype.val
    (start_eq z.val z.2)).symm)
  change L (delay z.val, top z.val) = h z; rw [e, h₀]
  apply congrArg h; apply Subtype.ext; simpa [first, e] using ray_sample z.val

-- In the other direction embed the original disk with half radius. Collapse the time
-- coordinate to zero at the outer radius, so no side lift has to be chosen.
private def halfDisk : C(D, D) := ⟨fun x ↦ ⟨(1 / 2 : ℝ) • x.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [mem_closedBall_zero_iff.mp x.2])⟩,
  (continuous_const.smul continuous_subtype_val).subtype_mk _⟩
private def expand : C(I × D, I × D) :=
  ⟨fun z ↦ (unitInterval.symm (start z.2) * z.1, (ray (0, z.2)).2),
    (unitInterval.continuous_symm.comp (start.continuous.comp continuous_snd)).mul continuous_fst
      |>.prodMk ((ray.continuous.comp (continuous_const.prodMk continuous_snd)).snd)⟩

private theorem expand_half (t : I) (x : D) : expand (t, halfDisk x) = (t, x) := by
  have h : scale (halfDisk x) = 1 / 2 := by
    apply max_eq_left; change ‖(1 / 2 : ℝ) • x.val‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.mp x.2]
  have h₀ : start (halfDisk x) = 0 := Subtype.ext (by change 2 - (scale _)⁻¹ = 0; rw [h]; norm_num)
  apply Prod.ext
  · change unitInterval.symm (start (halfDisk x)) * t = t
    rw [h₀, unitInterval.symm_zero, one_mul]
  · apply Subtype.ext; change width (advance (0, halfDisk x)) • ((1 / 2 : ℝ) • x.val) = x.val
    rw [advance_zero, h₀, smul_smul]; norm_num [width]

private theorem expand_base (z : I × D) (hz : z ∈ horn) : (expand z).1 = 0 := by
  change unitInterval.symm (start z.2) * z.1 = 0
  rcases hz with h | h
  · rw [h, mul_zero]
  · have he : start z.2 = 1 := Subtype.ext (by
      change 2 - (max _ ‖z.2.val‖)⁻¹ = 1; rw [h]; norm_num)
    rw [he, unitInterval.symm_one, zero_mul]

private theorem of_lift {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] (p : C(Y, B))
    (hl : ∀ (K : C(I × D, B)) (h : C(horn, Y)), (∀ z : horn, p (h z) = K z.val) →
      ∃ L : C(I × D, Y), (∀ z, p (L z) = K z) ∧ ∀ z : horn, L z.val = h z)
    (g : C(D, Y)) (H : C(I × D, B)) (eh : ∀ x, H (0, x) = p (g x)) :
    ∃ L : C(I × D, Y), (∀ x, L (0, x) = g x) ∧ ∀ z, p (L z) = H z := by
  let h := g.comp (ContinuousMap.snd.comp (expand.comp (subtypeVal horn)))
  obtain ⟨L, hL, fixL⟩ := hl (H.comp expand) h (fun z ↦ by
    change p (g (expand z.val).2) = H (expand z.val)
    simpa only [← expand_base z.val z.2] using (eh (expand z.val).2).symm)
  refine ⟨L.comp ((ContinuousMap.id I).prodMap halfDisk), fun x ↦ ?_, fun z ↦ ?_⟩
  · exact (fixL ⟨(0, halfDisk x), Or.inl rfl⟩).trans (congrArg (fun z ↦ g z.2) (expand_half 0 x))
  · exact (hL _).trans (congrArg H (expand_half z.1 z.2))

end DiskRay

variable {Y B : Type*} [TopologicalSpace Y] [TopologicalSpace B] {p : C(Y, B)}
local notation "D" n => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "Horn" n =>
  (Set.ofPred fun z : I × D n ↦ Prod.fst z = 0 ∨ ‖Subtype.val (Prod.snd z)‖ = 1)

/-- **Disk lifting is equivalent to relative disk lifting.** A map is a Serre fibration if
and only if, for each disk $D^n$, a homotopy on the disk can be lifted extending any given
lift on $\{0\}\times D^n\,\cup\, I\times\partial D^n$. The lift agrees with the prescribed
one throughout that union, not just up to homotopy. This includes the zero-dimensional disk.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.2, discussion of Theorem 4.41, p. 376. -/
theorem iff_lift_diskCylinder : p.IsSerreFibration ↔
    ∀ (n : ℕ) (H : C(I × D n, B)) (h : C(Horn n, Y)), (∀ z : Horn n, p (h z) = H z.val) →
      ∃ L : C(I × D n, Y), (∀ z, p (L z) = H z) ∧ ∀ z : Horn n, L z.val = h z := by
  constructor
  · intro hp n; apply DiskRay.lift p
    intro g K hg
    let e : (D n) ≃ₜ TopCat.disk.{0} n := Homeomorph.ulift.symm
    obtain ⟨L, h₀, hL⟩ := hp n (g.comp (ofClass e.symm))
      (K.comp ((ContinuousMap.id I).prodMap (ofClass e.symm))) (fun x ↦ hg (e.symm x))
    exact ⟨L.comp ((ContinuousMap.id I).prodMap (ofClass e)), fun x ↦ h₀ (e x),
      fun z ↦ hL (z.1, e z.2)⟩
  · intro h n g H hg
    let e : (D n) ≃ₜ TopCat.disk.{0} n := Homeomorph.ulift.symm
    obtain ⟨L, h₀, hL⟩ := DiskRay.of_lift p (h n) (g.comp (ofClass e))
      (H.comp ((ContinuousMap.id I).prodMap (ofClass e))) (fun x ↦ hg (e x))
    exact ⟨L.comp ((ContinuousMap.id I).prodMap (ofClass e.symm)), fun x ↦ h₀ (e.symm x),
      fun z ↦ hL (z.1, e.symm z.2)⟩

section CW

open CategoryTheory TopCat
universe u
variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))

-- A lifting problem for a homotopy is a lifting problem for the map sending a path in E
-- to its starting point and its projected path in B.
private abbrev PathData (p : C(E, B)) := {v : E × C(I, B) // p v.1 = v.2 0}
private def pathComparison : TopCat.of C(I, E) ⟶ TopCat.of (PathData p) := TopCat.ofHom
  ⟨fun a ↦ ⟨(a 0, p.comp a), rfl⟩,
    ((continuous_eval_const 0).prodMk (continuous_postcomp p)).subtype_mk _⟩

private theorem diskBoundary_lifts (hp : p.IsSerreFibration) (n : ℕ) :
    HasLiftingProperty (diskBoundaryInclusion.{u} n) (pathComparison p) := by
  classical
  constructor; intro a d sq
  let S : Set (D n) := {x | ‖x.val‖ = 1}
  let up : C(D n, disk.{u} n) := ofClass Homeomorph.ulift.symm
  let edge : C(S, diskBoundary.{u} n) := ⟨fun x ↦ ULift.up ⟨x.val.val,
    mem_sphere_zero_iff_norm.mpr x.2⟩, continuous_uliftUp.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  let forget : C(PathData p, E × C(I, B)) := ⟨Subtype.val, continuous_subtype_val⟩
  let ini := ContinuousMap.fst.comp (forget.comp (d.hom.comp up))
  let H := ((ContinuousMap.snd.comp (forget.comp (d.hom.comp up))).uncurry).comp prodSwap
  let side := (a.hom.comp edge).uncurry.comp prodSwap
  have join (x : S) : side (0, x) = ini x.val :=
    congrArg (fun v : PathData p ↦ v.val.1) (ConcreteCategory.congr_hom sq.w (edge x))
  let k (z : Horn n) := if h : z.val.2 ∈ S then side (z.val.1, ⟨z.val.2, h⟩) else ini z.val.2
  have bot (x : D n) : k ⟨(0, x), Or.inl rfl⟩ = ini x := by
    dsimp only [k]; split <;> first | exact join _ | rfl
  have wall (t : I) (x : S) : k ⟨(t, x.val), Or.inr x.2⟩ = side (t, x) := dite_eq_left x.2
  have kc : Continuous k := by
    let A : Set (Horn n) := {z | z.val.1 = 0}
    let C : Set (Horn n) := {z | z.val.2 ∈ S}
    have ca : IsClosed A :=
      isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    have cc : IsClosed C := isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))) continuous_const
    rw [← continuousOn_univ, ← show A ∪ C = univ from eq_univ_of_forall fun z ↦ z.2]
    apply ContinuousOn.union_of_isClosed _ _ ca cc
    · apply (ini.continuous.comp (continuous_snd.comp continuous_subtype_val)).continuousOn.congr
      rintro ⟨⟨t, x⟩, hz⟩ ht; change t = 0 at ht; subst t; exact bot x
    · apply continuousOn_iff_continuous_domRestrict.mpr
      let j : C(C, I × S) := ⟨fun z ↦ (z.val.val.1, ⟨z.val.val.2, z.2⟩), by fun_prop⟩
      exact (side.continuous.comp j.continuous).congr fun z ↦ (wall _ ⟨_, z.2⟩).symm
  obtain ⟨L, hL, hfix⟩ := iff_lift_diskCylinder.mp hp n H ⟨k, kc⟩ (by
    rintro ⟨⟨t, x⟩, ht | hx⟩
    · change t = 0 at ht; subst t; exact (congrArg p (bot x)).trans (d (up x)).2
    · exact (congrArg p (wall t ⟨x, hx⟩)).trans (congrArg (fun v : PathData p ↦ v.val.2 t)
        (ConcreteCategory.congr_hom sq.w (edge ⟨x, hx⟩))))
  let l := ((L.comp prodSwap).curry).comp (ofClass Homeomorph.ulift)
  refine CommSq.HasLift.mk' ⟨TopCat.ofHom l, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext; rintro ⟨x⟩; apply ContinuousMap.ext; intro t
    let s : S := ⟨⟨x.val, sphere_subset_closedBall x.2⟩, mem_sphere_zero_iff_norm.mp x.2⟩
    exact (hfix ⟨(t, s.val), Or.inr s.2⟩).trans (wall t s)
  · apply ConcreteCategory.hom_ext; rintro ⟨x⟩; apply Subtype.ext; apply Prod.ext
    · exact (hfix ⟨(0, x), Or.inl rfl⟩).trans (bot x)
    · exact ContinuousMap.ext fun t ↦ hL (t, x)

variable {p} in
/-- **Serre fibrations lift homotopies relative to CW subspaces.** Suppose $X$ is obtained
from $A$ by attaching disks in increasing dimensions. Let $p:E\to B$ be a Serre fibration.
A homotopy $I\times X\to B$ lifts starting at a prescribed map $X\to E$ and agreeing on
$I\times A$ with a prescribed lift there, provided the two prescriptions agree at time zero.
There is no finiteness or local finiteness hypothesis on the cells.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.2, discussion of Theorem 4.41, p. 376. -/
theorem exists_lift_relativeCW (hp : p.IsSerreFibration) {X A : TopCat.{u}} (i : A ⟶ X)
    (c : TopCat.RelativeCWComplex i) (H : C(I × X, B)) (g : C(X, E)) (s : C(I × A, E))
    (hg : ∀ x, p (g x) = H (0, x)) (hs : ∀ t a, p (s (t, a)) = H (t, i a))
    (h₀ : ∀ a, s (0, a) = g (i a)) :
    ∃ L : C(I × X, E), (∀ z, p (L z) = H z) ∧ (∀ x, L (0, x) = g x) ∧
      ∀ t a, L (t, i a) = s (t, a) := by
  let W := MorphismProperty.ofHoms (diskBoundaryInclusion.{u})
  have hrl : W.rlp (pathComparison p) := by rintro _ _ _ ⟨n⟩; exact diskBoundary_lifts p hp n
  have cw := c.transfiniteCompositionOfShape' («I» := W) fun γ ↦ MorphismProperty.ofHoms.mk γ.j
  have := W.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp ℕ _ ⟨cw⟩ _ hrl
  let a := TopCat.ofHom (s.comp prodSwap).curry
  let d : X ⟶ TopCat.of (PathData p) := TopCat.ofHom ⟨fun x ↦ ⟨(g x, (H.comp prodSwap).curry x),
    hg x⟩, (g.continuous.prodMk (H.comp prodSwap).curry.continuous).subtype_mk _⟩
  have sq : CommSq a i (pathComparison p) d := ⟨ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (Prod.ext (h₀ x) (ContinuousMap.ext fun t ↦ hs t x))⟩
  refine ⟨sq.lift.hom.uncurry.comp prodSwap, fun z ↦ ?_, fun x ↦ ?_, fun t x ↦ ?_⟩
  · exact congrArg (fun v : PathData p ↦ v.val.2 z.1) (ConcreteCategory.congr_hom sq.fac_right z.2)
  · exact congrArg (fun v : PathData p ↦ v.val.1) (ConcreteCategory.congr_hom sq.fac_right x)
  · exact DFunLike.congr_fun (ConcreteCategory.congr_hom sq.fac_left x) t

end CW
end ContinuousMap.IsSerreFibration
