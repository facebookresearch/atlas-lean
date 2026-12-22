/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Covering.CyclicWedge
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.Homotopy.Equiv
import MathlibExt.Topology.Convenient.ProperQuotientProduct
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! # The coordinate spine of a punctured torus

A centered cube presents the torus. Expand each nonzero radius to the cube boundary;
where opposite faces have been identified the expansion is already stationary.
-/

public noncomputable section

open Function Set Metric Topology unitInterval

namespace PuncturedTorus

@[expose] def center (ι : Type*) : UnitAddTorus ι := fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle)

abbrev Punctured (ι : Type*) := ↥({center ι}ᶜ : Set (UnitAddTorus ι))

@[expose] def spine (ι : Type*) : Set (UnitAddTorus ι) := {z | ∃ i, z i = 0}

variable {ι : Type*}
private lemma half_ne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ 0 := by
  intro e
  have h := (AddCircle.coe_eq_zero_iff_of_mem_Ico (by norm_num : (1 / 2 : ℝ) ∈ Ico 0 1)).mp e
  norm_num at h

private lemma spine_ne {z : UnitAddTorus ι} (h : z ∈ spine ι) : z ≠ center ι := by
  obtain ⟨i, hi⟩ := h; rintro rfl; exact half_ne hi

def inclusion : C(spine ι, Punctured ι) :=
  ⟨fun z ↦ ⟨z.val, spine_ne z.property⟩, (continuous_subtype_val).subtype_mk _⟩

@[simp] theorem inclusion_val (z : spine ι) : (inclusion z).val = z.val := by rfl

variable [Fintype ι]

abbrev Cube (ι : Type*) [Fintype ι] := ↥(closedBall (0 : ι → ℝ) 1)

private def turn (s : ℝ) : UnitAddCircle := (((s + 1) / 2 : ℝ) : UnitAddCircle)

def project (x : Cube ι) : UnitAddTorus ι := fun i ↦ turn (x.val i)

private lemma coord (x : Cube ι) (i : ι) : |x.val i| ≤ 1 := by
  exact (norm_le_pi_norm x.val i).trans (mem_closedBall_zero_iff.mp x.property)

private lemma turn_zero {s : ℝ} (hs : |s| ≤ 1) : turn s = 0 ↔ |s| = 1 := by
  obtain ⟨lo, hi⟩ := abs_le.mp hs
  rcases eq_or_lt_of_le hi with rfl | lt
  · norm_num [turn, AddCircle.coe_period]
  · have h : (s+1)/2 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [turn, AddCircle.coe_eq_zero_iff_of_mem_Ico h, abs_eq (by norm_num : (0:ℝ) ≤ 1)]
    constructor
    · intro e; right; linarith
    · rintro (e | e) <;> linarith

private lemma turn_inj {s t : ℝ} (hs : |s| < 1) (ht : |t| < 1) (h : turn s = turn t) : s = t := by
  obtain ⟨_, _⟩ := abs_lt.mp hs; obtain ⟨_, _⟩ := abs_lt.mp ht
  have eq := AddCircle.injOn_coe_Ico (1 : ℝ) 0 (x₁ := (s+1)/2) (x₂ := (t+1)/2)
    (by constructor <;> linarith) (by constructor <;> linarith) h
  linarith

private lemma project_spine (x : Cube ι) : project x ∈ spine ι ↔ ‖x.val‖ = 1 := by
  have bound := mem_closedBall_zero_iff.mp x.property
  constructor
  · rintro ⟨i, hi⟩
    have h : |x.val i| = 1 := (turn_zero (coord x i)).mp hi
    exact le_antisymm bound (h.ge.trans (norm_le_pi_norm x.val i))
  · intro e; by_contra hn
    have lt : ‖x.val‖ < 1 := (pi_norm_lt_iff zero_lt_one).mpr fun i ↦ by
      apply lt_of_le_of_ne (coord x i); intro hi; exact hn ⟨i, (turn_zero (coord x i)).mpr hi⟩
    linarith

theorem project_center (x : Cube ι) : project x = center ι ↔ x.val = 0 := by
  constructor
  · intro eq
    have h : project x ∉ spine ι := fun h ↦ spine_ne h eq
    have lt := lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.property) (mt (project_spine x).mpr h)
    funext i; change x.val i = (0 : ℝ)
    exact turn_inj ((norm_le_pi_norm x.val i).trans_lt lt) (by norm_num) (by
      simpa only [project, center, turn, zero_add] using congrFun eq i)
  · intro eq; funext i; simp [project, center, turn, eq]

@[expose] def cubePoint (v : Cube ι) (h : v.val ≠ 0) : Punctured ι :=
  ⟨project v, fun e ↦ h ((project_center v).mp e)⟩

private lemma unique_interior {x y : Cube ι} (e : project x = project y)
    (h : project x ∉ spine ι) : x = y := by
  have lt (w : Cube ι) (hw : project w ∉ spine ι) : ‖w.val‖ < 1 :=
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp w.property) (mt (project_spine w).mpr hw)
  apply Subtype.ext; funext i
  exact turn_inj ((norm_le_pi_norm x.val i).trans_lt (lt x h))
    ((norm_le_pi_norm y.val i).trans_lt (lt y (e ▸ h))) (congrFun e i)

private lemma onto : Surjective (project (ι := ι)) := by
  intro z; choose a ha eq using fun i ↦ AddCircle.eq_coe_Ico (z i)
  let v (i : ι) := 2 * a i - 1
  have hv : v ∈ closedBall (0 : ι → ℝ) 1 := by
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; change |2 * a i - 1| ≤ 1
    rw [abs_le]; constructor <;> linarith [(ha i).1, (ha i).2]
  refine ⟨⟨v, hv⟩, funext fun i ↦ ?_⟩
  change (((2 * a i - 1 + 1) / 2 : ℝ) : UnitAddCircle) = z i
  simpa using eq i

private lemma continuous_project : Continuous (project (ι := ι)) := by
  apply continuous_pi; intro i
  apply (AddCircle.continuous_mk' (1 : ℝ)).comp
  exact (((continuous_apply i).comp continuous_subtype_val).add continuous_const).div_const 2

private abbrev Lift (ι : Type*) [Fintype ι] := ↥(project ⁻¹' ({center ι}ᶜ : Set (UnitAddTorus ι)))

private def toP (x : Lift ι) : Punctured ι := ⟨project x.val, x.property⟩
private lemma pos (x : Lift ι) : 0 < ‖x.val.val‖ :=
  norm_pos_iff.mpr fun e ↦ x.property ((project_center x.val).mpr e)

private def factor (t : I) (x : Lift ι) : ℝ := (1-t.val) + t.val / ‖x.val.val‖
private lemma factor_pos (t : I) (x : Lift ι) : 0 < factor t x := by
  unfold factor; rcases eq_or_lt_of_le t.property.2 with e | e
  · rw [e]; simpa using one_div_pos.mpr (pos x)
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr e) (div_nonneg t.property.1 (pos x).le)

private lemma radial_norm (t : I) (x : Lift ι) :
    ‖factor t x • x.val.val‖ = (1-t.val) * ‖x.val.val‖ + t.val := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (factor_pos t x), factor, add_mul,
    div_mul_cancel₀ _ (pos x).ne']

private def moved (t : I) (x : Lift ι) : Cube ι := ⟨factor t x • x.val.val, by
  rw [mem_closedBall_zero_iff, radial_norm]; nlinarith [mem_closedBall_zero_iff.mp x.val.property,
    mul_nonneg (sub_nonneg.mpr t.property.2)
      (sub_nonneg.mpr (mem_closedBall_zero_iff.mp x.val.property))]⟩

private def model (t : I) (x : Lift ι) : Punctured ι := ⟨project (moved t x), by
  intro eq; have e := (project_center _).mp eq
  exact (smul_ne_zero (factor_pos t x).ne' (norm_pos_iff.mp (pos x))) e⟩

private lemma model_fixed (t : I) {x : Lift ι} (h : (toP x).val ∈ spine ι) : model t x = toP x := by
  have k := (project_spine x.val).mp h
  have fac : factor t x = 1 := by simp [factor, k]
  apply Subtype.ext; apply congrArg project; apply Subtype.ext
  change factor t x • x.val.val = x.val.val; rw [fac, one_smul]

private def chooseLift (z : Punctured ι) : Lift ι :=
  ⟨(onto z.val).choose, by
    change project _ ≠ center ι; rw [(onto z.val).choose_spec]; exact z.property⟩
private lemma choose_spec (z : Punctured ι) : toP (chooseLift z) = z :=
  Subtype.ext (onto z.val).choose_spec

private lemma model_eq (t : I) {a b : Lift ι} (e : toP a = toP b) : model t a = model t b := by
  by_cases h : (toP a).val ∈ spine ι
  · exact (model_fixed t h).trans (e.trans (model_fixed t (e ▸ h)).symm)
  · exact congrArg (model t) (Subtype.ext (unique_interior (congrArg Subtype.val e) h))

private lemma continuous_model : Continuous (fun p : I × Lift ι ↦ model p.1 p.2) := by
  have xv : Continuous (fun p : I × Lift ι ↦ p.2.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)
  have tv : Continuous (fun p : I × Lift ι ↦ p.1.val) := continuous_subtype_val.comp continuous_fst
  have cf : Continuous (fun p : I × Lift ι ↦ factor p.1 p.2) :=
    (continuous_const.sub tv).add (tv.div xv.norm fun p ↦ (pos p.2).ne')
  exact (continuous_project.comp ((cf.smul xv).subtype_mk _)).subtype_mk _

private lemma descend : Continuous (fun p : I × Punctured ι ↦ model p.1 (chooseLift p.2)) := by
  let q := Prod.map (id : I → I) (project (ι := ι))
  have compact : CompactSpace (Cube ι) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hq : IsQuotientMap q := IsQuotientMap.prodMap_right_of_compact_to_t2 continuous_project onto
  let U : Set (I × UnitAddTorus ι) := Prod.snd ⁻¹' {center ι}ᶜ
  have ou : IsOpen U := isOpen_compl_singleton.preimage continuous_snd
  let f (p : U) : Punctured ι := model p.val.1 (chooseLift ⟨p.val.2, p.property⟩)
  have cf : Continuous f := by
    apply (hq.restrictPreimage_isOpen ou).continuous_iff.mpr
    let j (p : ↥(q ⁻¹' U)) : I × Lift ι := (p.val.1, ⟨p.val.2, p.property⟩)
    have cj : Continuous j := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (continuous_model.comp cj).congr (fun p ↦ model_eq _ (choose_spec _).symm)
  let k (p : I × Punctured ι) : U := ⟨(p.1, p.2.val), p.2.property⟩
  exact cf.comp ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ :
    Continuous k)

/- The entire motion has joint continuity, including the identified opposite faces. -/
def motion : C(I × Punctured ι, Punctured ι) := ⟨_, descend⟩

private lemma motion_proj (t : I) (x : Lift ι) : motion (t, toP x) = model t x :=
  model_eq _ (choose_spec _)

/-- **The radial motion on a cubical representative of a punctured torus.** Write a
point of the torus in centered cube coordinates $v_i\in[-1,1]$, so that coordinate $i$
is $(v_i+1)/2$ modulo one. If $v\ne0$ and $r=\max_i|v_i|$, at time $t$ replace $v$
by $(1-t+t/r)v$ before projecting. The formula gives the same torus point for every
choice of representative on opposite faces.

Source: Derived here for the deformation retraction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 1, p. 18. The formula in arbitrary finite dimension is derived. -/
theorem motion_formula (t : I) (v : Cube ι) (h : v.val ≠ 0) (i : ι) :
    (motion (t, cubePoint v h)).val i =
      ((((1 - t.val + t.val / ‖v.val‖) * v.val i + 1) / 2 : ℝ) : UnitAddCircle) := by
  let w : Lift ι := ⟨v, (cubePoint v h).property⟩
  exact congrArg (fun z : Punctured ι ↦ z.val i) (motion_proj t w)

@[simp] theorem motion_zero (z : Punctured ι) : motion (0, z) = z := by
  let w := chooseLift z
  have eq := motion_proj 0 w
  rw [show toP w = z from choose_spec z] at eq
  refine eq.trans ((Subtype.ext (congrArg project ?_)).trans (choose_spec z))
  apply Subtype.ext; change factor 0 w • w.val.val = w.val.val; simp [factor]

theorem motion_fixed (t : I) {z : Punctured ι} (h : z.val ∈ spine ι) : motion (t, z) = z := by
  let w := chooseLift z
  exact (model_fixed (x := w) t ((choose_spec z).symm ▸ h)).trans (choose_spec z)

private lemma terminal_mem (z : Punctured ι) : (motion (1, z)).val ∈ spine ι := by
  let w := chooseLift z
  apply (project_spine (moved 1 w)).mpr
  change ‖factor 1 w • w.val.val‖ = 1
  rw [radial_norm]; simp

def retract : C(Punctured ι, spine ι) := ⟨fun z ↦ ⟨(motion (1, z)).val, terminal_mem z⟩,
  (continuous_subtype_val.comp (motion.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _⟩

@[simp] theorem retract_inclusion (a : spine ι) : retract (inclusion a) = a :=
  Subtype.ext (congrArg (fun z : Punctured ι ↦ z.val)
    (motion_fixed 1 (z := inclusion a) a.property))

/-- **The coordinate fat wedge is a strong deformation retract of a punctured torus.**
In a finite product of unit circles remove the point all of whose coordinates are $1/2$
modulo one. The identity deforms to a retraction onto the union of the coordinate
subtori where some coordinate is zero. Each point of that union is stationary throughout.

Source: Derived here from the two-circle case posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 1, p. 18. -/
def deformation : (ContinuousMap.id (Punctured ι)).HomotopyRel (inclusion.comp retract)
    (Subtype.val ⁻¹' spine ι) where
  toFun := motion
  continuous_toFun := motion.continuous
  map_zero_left := motion_zero
  map_one_left := fun _ ↦ rfl
  prop' t _ h := motion_fixed t h

/- The punctured cubical torus and its spine are homotopy equivalent by the radial
retraction and the literal inclusion. -/
def spineEquiv : ContinuousMap.HomotopyEquiv (Punctured ι) (spine ι) where
  toFun := retract
  invFun := inclusion
  left_inv := ⟨deformation.toHomotopy.symm⟩
  right_inv := by
    have eq : (retract (ι := ι)).comp inclusion = ContinuousMap.id _ :=
      ContinuousMap.ext (fun a ↦ retract_inclusion a)
    rw [eq]

private def onRay (v : Cube ι) (t : I) : Cube ι := ⟨t.val • v.val, by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans
    (mem_closedBall_zero_iff.mp v.property)⟩

private lemma ray_end {v : Cube ι} (hv : ‖v.val‖ = 1) {t : I} (ht : 0 < t.val) :
    ∃ z : Punctured ι, z.val = project (onRay v t) ∧ (retract z).val = project v := by
  have nr : ‖(onRay v t).val‖ = t.val := by
    change ‖t.val • v.val‖ = _; rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  let w : Lift ι := ⟨onRay v t, fun eq ↦ ht.ne' (nr.symm.trans
    (norm_eq_zero.mpr ((project_center _).mp eq)))⟩
  refine ⟨toP w, rfl, ?_⟩
  change (motion (1, toP w)).val = project v
  rw [motion_proj]; apply congrArg project; apply Subtype.ext
  change factor 1 w • (t.val • v.val) = v.val
  rw [smul_smul]; simp [factor, w, nr, ht.ne']

/-- **When the radial extension from the torus spine extends across the puncture.**
Let $f$ be a continuous map from the coordinate spine of a finite torus to a
Hausdorff space. Its particular radial extension $f\circ r$ to the punctured torus
extends continuously to the entire torus exactly when there is a target value
taken by $f$ on the whole spine. This does not rule out some other, nonradial extension of $f$.

Source: Derived here from the radial construction for the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 1, p. 18. -/
theorem extension_iff {Y : Type*} [TopologicalSpace Y] [T2Space Y] (f : C(spine ι, Y)) :
    (∃ g : C(UnitAddTorus ι, Y), ∀ z : Punctured ι, g z.val = f (retract z)) ↔
      ∃ y : Y, ∀ a : spine ι, f a = y := by
  constructor
  · rintro ⟨g, hg⟩; refine ⟨g (center ι), fun a ↦ ?_⟩
    obtain ⟨v, ev⟩ := onto a.val
    have hv : ‖v.val‖ = 1 := (project_spine _).mp (ev.symm ▸ a.property)
    let h (t : I) := g (project (onRay v t))
    have ch : Continuous h := g.continuous.comp (continuous_project.comp
      ((continuous_subtype_val.smul continuous_const).subtype_mk _))
    have he : EqOn h (fun _ ↦ f a) (Ioi 0) := by
      intro t ht
      obtain ⟨z, hz, hr⟩ := ray_end hv ht
      exact ((congrArg g hz).symm.trans (hg z)).trans (congrArg f (Subtype.ext (hr.trans ev)))
    have hz : (0 : I) ∈ closure (Ioi (0 : I)) := by
      rw [closure_Ioi' (show (Ioi (0 : I)).Nonempty from ⟨1, zero_lt_one⟩)]; exact le_rfl
    have hc : project (onRay v 0) = center ι := (project_center _).mpr (by simp [onRay])
    exact (he.closure ch continuous_const hz).symm.trans (congrArg g hc)
  · rintro ⟨y, h⟩; exact ⟨ContinuousMap.const _ y, fun z ↦ (h (retract z)).symm⟩

@[expose] def reindex {κ : Type*} (e : κ ≃ ι) (z : Punctured ι) : Punctured κ :=
  ⟨z.val ∘ e, fun eq ↦ z.property (funext fun i ↦ by simpa [center] using congrFun eq (e.symm i))⟩

private lemma perm_norm {κ : Type*} [Fintype κ] (e : κ ≃ ι) (v : ι → ℝ) : ‖v ∘ e‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr; intro k; exact norm_le_pi_norm v (e k)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr; intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      norm_le_pi_norm (v ∘ e) (e.symm i)

/-- **Cubical deformation commutes with permutations of the circle coordinates.**
Relabeling the factors of the punctured torus before the radial homotopy gives the
same relabeling of its value at every time, not only at the terminal retraction.

Source: Derived here from the cubical formula for the problem posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 1, p. 18. -/
theorem motion_reindex {κ : Type*} [Fintype κ] (e : κ ≃ ι) (t : I) (z : Punctured ι)
    (k : κ) :
    (motion (t, reindex e z)).val k = (motion (t, z)).val (e k) := by
  have hz := (reindex e z).property
  let x := chooseLift z
  let y : Cube κ := ⟨x.val.val ∘ e, mem_closedBall_zero_iff.mpr
    ((perm_norm e x.val.val).le.trans (mem_closedBall_zero_iff.mp x.val.property))⟩
  have hy : project y = z.val ∘ e :=
    funext fun j ↦ congrFun (congrArg Subtype.val (choose_spec z)) (e j)
  let a : Lift κ := ⟨y, fun eq ↦ hz (hy.symm.trans eq)⟩
  have ea : toP a = (⟨z.val ∘ e, hz⟩ : Punctured κ) := Subtype.ext hy
  change (motion (t, (⟨z.val ∘ e, hz⟩ : Punctured κ))).val k = _
  rw [← ea, motion_proj]
  have ex := congrArg (fun b : Punctured ι ↦ b.val (e k)) (motion_proj t x)
  rw [show toP x = z from choose_spec z] at ex
  apply Eq.trans _ ex.symm
  change turn (factor t a * (x.val.val (e k))) = turn (factor t x * (x.val.val (e k)))
  have eq : factor t a = factor t x := by
    unfold factor; rw [show ‖a.val.val‖ = _ from perm_norm e x.val.val]
  rw [eq]

abbrev PairTorus := UnitAddCircle × UnitAddCircle
abbrev pairCenter : PairTorus := (center (Fin 2) 0, center (Fin 2) 1)
abbrev PairMinus := ↥({pairCenter}ᶜ : Set PairTorus)
abbrev Axes := CyclicWedgeCover.base (0 : UnitAddCircle)

private def pairModel : Punctured (Fin 2) ≃ₜ PairMinus :=
  (Homeomorph.finTwoArrow (X := UnitAddCircle)).subtype (fun z ↦ by
    change (z ≠ center _) ↔ (z 0, z 1) ≠ pairCenter
    constructor
    · intro h e; apply h; funext i; fin_cases i
      · exact congrArg Prod.fst e
      · exact congrArg Prod.snd e
    · rintro h rfl; exact h rfl)

def squarePoint (v : Cube (Fin 2)) (h : v.val ≠ 0) : PairMinus := pairModel (cubePoint v h)

@[simp] theorem squarePoint_val (v : Cube (Fin 2)) (h : v.val ≠ 0) :
    (squarePoint v h).val = (project v 0, project v 1) := by rfl

private def axesModel : spine (Fin 2) ≃ₜ Axes :=
  (Homeomorph.finTwoArrow (X := UnitAddCircle)).subtype (fun z ↦ by
    change (∃ i, z i = 0) ↔ (z 0 = 0 ∨ z 1 = 0)
    constructor
    · rintro ⟨i, hi⟩; fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)

private lemma axes_ne (a : Axes) : a.val ≠ pairCenter := by
  rintro e
  rcases a.property with h | h
  · exact half_ne ((congrArg Prod.fst e).symm.trans h)
  · exact half_ne ((congrArg Prod.snd e).symm.trans h)

def axesIncl : C(Axes, PairMinus) :=
  ⟨fun a ↦ ⟨a.val, axes_ne a⟩, continuous_subtype_val.subtype_mk _⟩

def axesRetract : C(PairMinus, Axes) :=
  ⟨fun z ↦ axesModel (retract (pairModel.symm z)),
    axesModel.continuous.comp (retract.continuous.comp pairModel.symm.continuous)⟩

private lemma axesIncl_model (a : spine (Fin 2)) :
    axesIncl (axesModel a) = pairModel (inclusion a) := rfl

private lemma spine_of_axes (z : PairMinus) (h : z.val ∈ Axes) :
    (pairModel.symm z).val ∈ spine (Fin 2) := by
  rcases h with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

@[simp] theorem axesRetract_incl (a : Axes) : axesRetract (axesIncl a) = a := by
  obtain ⟨b, rfl⟩ := axesModel.surjective a
  rw [axesIncl_model]; change axesModel (retract (pairModel.symm (pairModel (inclusion b)))) = _
  rw [pairModel.symm_apply_apply, retract_inclusion]

/-- **The punctured two-torus strongly deformation retracts onto its meridian and longitude.**
Remove $(1/2,1/2)$ from the product of two unit circles written additively. The union
of the two coordinate circles through $(0,0)$ is a figure eight. There is a homotopy
from the identity of the punctured torus to the retraction onto these circles followed
by their inclusion. It fixes every point of both circles for the entire homotopy.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 1, p. 18. -/
def axesDeformation : (ContinuousMap.id PairMinus).HomotopyRel (axesIncl.comp axesRetract)
    (Subtype.val ⁻¹' Axes) where
  toFun p := pairModel (motion (p.1, pairModel.symm p.2))
  continuous_toFun := pairModel.continuous.comp (motion.continuous.comp
    (continuous_fst.prodMk (pairModel.symm.continuous.comp continuous_snd)))
  map_zero_left z := by rw [motion_zero, pairModel.apply_symm_apply]; rfl
  map_one_left z := (axesIncl_model (retract (pairModel.symm z))).symm
  prop' t z hz := by
    change pairModel (motion (t, pairModel.symm z)) = z
    rw [motion_fixed t (spine_of_axes z hz), pairModel.apply_symm_apply]

@[simp] theorem project_apply (v : Cube ι) (i : ι) : project v i =
    (((v.val i + 1) / 2 : ℝ) : UnitAddCircle) := by rfl

/-- **Coordinate formula for the punctured two-torus retraction.** Represent the
point by $(u,v)$ in the centered square, with $(u,v)\ne(0,0)$. Put $r=\max(|u|,|v|)$.
The retraction has circle coordinates $(1+u/r)/2$ and $(1+v/r)/2$, taken modulo one.
On a pair of identified sides it is already the identity.

Source: Derived here for the explicit deformation retraction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Chapter 0, Exercise 1, p. 18. -/
theorem axes_formula (v : Cube (Fin 2)) (h : v.val ≠ 0) :
    (axesRetract (squarePoint v h)).val =
      (((((v.val 0 / ‖v.val‖) + 1) / 2 : ℝ) : UnitAddCircle),
       ((((v.val 1 / ‖v.val‖) + 1) / 2 : ℝ) : UnitAddCircle)) := by
  let z := cubePoint v h
  change (axesRetract (pairModel z)).val = _
  change (axesModel (retract (pairModel.symm (pairModel z)))).val = _
  rw [pairModel.symm_apply_apply]; apply Prod.ext
  · change (motion (1, z)).val 0 = _
    simpa [div_eq_mul_inv, mul_comm] using motion_formula 1 v h 0
  · change (motion (1, z)).val 1 = _
    simpa [div_eq_mul_inv, mul_comm] using motion_formula 1 v h 1

abbrev MinusAt (p : PairTorus) := ↥({p}ᶜ : Set PairTorus)

/- Translate both marked circles so their common point is antipodal in both coordinates
   to the puncture. -/
@[expose] def axesAt (p : PairTorus) : Set (MinusAt p) :=
  {z | z.val.1 = p.1 - pairCenter.1 ∨ z.val.2 = p.2 - pairCenter.2}

private def recenter (p : PairTorus) : MinusAt p ≃ₜ PairMinus :=
  (Homeomorph.addRight (pairCenter - p)).subtype (fun z ↦ by
    change (z ≠ p) ↔ z + (pairCenter - p) ≠ pairCenter
    exact not_congr ⟨fun e ↦ by rw [e]; abel, fun e ↦ by
      have := congrArg (fun a : PairTorus ↦ a - (pairCenter - p)) e
      simpa [sub_sub_cancel, add_sub_cancel_right] using this⟩)

private lemma recenter_axes (p : PairTorus) (z : MinusAt p) :
    (recenter p z).val ∈ Axes ↔ z ∈ axesAt p := by
  change (z.val.1 + (pairCenter.1 - p.1) = 0 ∨ z.val.2 + (pairCenter.2 - p.2) = 0) ↔ _
  have test (a b c : UnitAddCircle) : a + (b - c) = 0 ↔ a = c - b := by
    rw [← neg_sub c b, ← sub_eq_add_neg, sub_eq_zero]
  exact or_congr (test ..) (test ..)

/-- **A translated meridian and longitude are a spine for any puncture of the torus.**
For any removed point $(a,b)$ there is a strong deformation retraction onto the union
of the circles with first coordinate $a-1/2$ or second coordinate $b-1/2$, modulo one.
Its terminal map has exactly that image, and its homotopy fixes both circles pointwise.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, Chapter 0, Exercise 1, p. 18. The marked formula follows here by translation. -/
theorem at_puncture (p : PairTorus) : ∃ r : C(MinusAt p, MinusAt p),
    range r = axesAt p ∧ Nonempty ((ContinuousMap.id _).HomotopyRel r (axesAt p)) := by
  let e := recenter p
  let r : C(MinusAt p, MinusAt p) := ⟨fun z ↦ e.symm (axesIncl (axesRetract (e z))),
    e.symm.continuous.comp (axesIncl.continuous.comp (axesRetract.continuous.comp e.continuous))⟩
  let H : (ContinuousMap.id _).HomotopyRel r (axesAt p) :=
    { toFun := fun w ↦ e.symm (axesDeformation (w.1, e w.2))
      continuous_toFun := e.symm.continuous.comp (axesDeformation.continuous.comp
        (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
      map_zero_left := fun z ↦ (congrArg e.symm (axesDeformation.apply_zero (e z))).trans
        (e.symm_apply_apply z)
      map_one_left := fun z ↦ congrArg e.symm (axesDeformation.apply_one (e z))
      prop' := fun t z hz ↦ (congrArg e.symm (axesDeformation.eq_fst t
        ((recenter_axes p z).mpr hz))).trans (e.symm_apply_apply z) }
  refine ⟨r, ?_, ⟨H⟩⟩
  ext z; constructor
  · rintro ⟨x, rfl⟩; apply (recenter_axes p _).mp
    change (e (e.symm (axesIncl (axesRetract (e x))))).val ∈ Axes
    rw [e.apply_symm_apply]; exact (axesRetract (e x)).property
  · intro hz; exact ⟨z, (H.fst_eq_snd hz).symm⟩

end PuncturedTorus
