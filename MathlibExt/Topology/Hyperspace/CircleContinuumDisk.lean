/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.CircleArcDistance
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! # Marked disk model of the circle's continuum hyperspace -/

public noncomputable section

open Metric Set Function Topology TopologicalSpace

namespace CircleContinuum

local notation "T" => UnitAddCircle
local notation "R" => Icc (0 : ℝ) (1/2)
local notation "C₁" => Subtype (fun K : NonemptyCompacts T ↦ IsConnected (K : Set T))
local notation "D" => closedBall (0 : ℂ) 1

/-- **The circular arc with a specified center and radius.**

Given a point of the circle of circumference one and a radius between zero and one half,
take the corresponding closed geodesic ball as an element of the hyperspace of subcontinua.
Radius zero gives a point and radius one half gives the whole circle.

Source: Arc parameters defined here for the subcontinua described in M. Đorić and J. Katić,
[*Polynomial entropy of induced homeomorphisms on
$C(\mathbb{S}^1)$*](https://arxiv.org/pdf/2509.06037v1), arXiv:2509.06037v1 (2025), §2.1, p. 3 and
the proof of Proposition 3, pp. 5–6. -/
@[expose]
def arc (c : T) (r : R) : C₁ := by
  let K : NonemptyCompacts T := ⟨⟨closedBall c (r : ℝ),isCompact_closedBall ..⟩,
    ⟨c,mem_closedBall_self r.prop.1⟩⟩
  exact ⟨K,(classification K).mpr ⟨c,r,rfl⟩⟩

private lemma covers : Surjective (fun p : T × R ↦ arc p.1 p.2) := by
  intro K; obtain ⟨c,r,he⟩ := (classification K.val).mp K.prop
  exact ⟨(c,r),Subtype.ext (NonemptyCompacts.ext he)⟩

private lemma arc_eq (c d : T) (r s : R) : arc c r = arc d s ↔
    r = s ∧ (c = d ∨ (r : ℝ) = 1/2) := by
  have h := same_arc c d r s
  exact ⟨fun e ↦ h.mp (congrArg (fun K : C₁ ↦ (K.val : Set T)) e),
    fun p ↦ Subtype.ext (NonemptyCompacts.ext (h.mpr p))⟩

private lemma arc_cont : Continuous (fun p : T × R ↦ arc p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr; intro p; apply Metric.continuousAt_iff.mpr
  intro ε he; refine ⟨ε/2,half_pos he,?_⟩; intro z hz
  rw [Prod.dist_eq,max_lt_iff] at hz
  change hausdorffDist (closedBall z.1 (z.2 : ℝ)) (closedBall p.1 (p.2 : ℝ)) < ε
  apply (arc_distance ..).trans_lt; apply lt_of_le_of_lt (min_le_left ..)
  have h : |(z.2 : ℝ) - p.2| < ε/2 := hz.2; linarith [hz.1]

private def radial (p : T × R) : ℂ := (1 - 2 * (p.2 : ℝ)) • (p.1.toCircle : ℂ)

private lemma radial_norm (p : T × R) : ‖radial p‖ = 1 - 2 * (p.2 : ℝ) := by
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith [p.2.prop.2]),
    Circle.norm_coe,mul_one]

private def polar (p : T × R) : D := ⟨radial p,mem_closedBall_zero_iff.mpr (by
  rw [radial_norm]; linarith [p.2.prop.1])⟩

private lemma polar_cont : Continuous polar := by
  have hc : Continuous (fun p : T × R ↦ p.1.toCircle) :=
    AddCircle.continuous_toCircle.comp continuous_fst
  change Continuous (fun p : T × R ↦ (⟨radial p,_⟩ : D))
  apply Continuous.subtype_mk; change Continuous (fun p : T × R ↦ _ • (p.1.toCircle : ℂ))
  exact ((continuous_const.sub
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))).smul
    (continuous_subtype_val.comp hc))

private lemma polar_eq (a b : T × R) : polar a = polar b ↔ arc a.1 a.2 = arc b.1 b.2 := by
  rw [arc_eq]; constructor
  · intro e; have n := congrArg (fun z : D ↦ ‖z.val‖) e
    change ‖radial a‖ = ‖radial b‖ at n; rw [radial_norm,radial_norm] at n
    have er : (a.2 : ℝ) = b.2 := by linarith
    refine ⟨Subtype.ext er,?_⟩; by_cases top : (a.2 : ℝ) = 1/2; · exact Or.inr top
    left; apply AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0); apply Circle.ext
    have eq := congrArg Subtype.val e; change _ • _ = _ • _ at eq; rw [← er] at eq
    have nz : (1 - 2 * (a.2 : ℝ)) ≠ 0 := by intro h; apply top; linarith
    exact smul_right_injective (M := ℂ) nz eq
  · rintro ⟨er,he | h⟩
    · exact congrArg polar (Prod.ext he er)
    · apply Subtype.ext; change radial a = radial b; dsimp only [radial]
      rw [← er,h]; norm_num

private lemma polar_onto : Surjective polar := by
  intro z; let r : R := ⟨(1 - ‖z.val‖)/2,by linarith [mem_closedBall_zero_iff.mp z.prop],
    by linarith [norm_nonneg z.val]⟩
  have w : 1-2*(r : ℝ) = ‖z.val‖ := by dsimp [r]; ring
  by_cases hz : z.val = 0
  · refine ⟨(0,r),Subtype.ext ?_⟩; change _ • _ = z.val; rw [w,hz]; simp
  have hpos := norm_pos_iff.mpr hz
  let u : Circle := ⟨‖z.val‖⁻¹ • z.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos),inv_mul_cancel₀ hpos.ne'])⟩
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨(e.symm u,r),Subtype.ext ?_⟩
  change (1-2*(r : ℝ)) • ((e.symm u).toCircle : ℂ) = z.val
  rw [w,← AddCircle.homeomorphCircle_apply (one_ne_zero : (1 : ℝ) ≠ 0),
    show e (e.symm u) = u from e.apply_symm_apply _]
  change ‖z.val‖ • ‖z.val‖⁻¹ • z.val = z.val; rw [smul_smul,mul_inv_cancel₀ hpos.ne',one_smul]

/-- **Marked disk homeomorphism for the hyperspace of circular subcontinua.**

The nonempty compact connected subsets of the circle of circumference one, with Hausdorff
(or Vietoris) topology, are homeomorphic to the closed complex unit disk. The arc with center
$c$ and geodesic radius $r$ goes to $(1-2r)e^{2\pi i c}$. In particular the singletons
parametrize the boundary, and the whole circle corresponds to the origin. This is a
homeomorphism, not an isometry to the Euclidean metric of the disk.

Source: Classical disk identification, formalized here with the indicated polar coordinates. M.
Đorić and J. Katić, [*Polynomial entropy of induced homeomorphisms on
$C(\mathbb{S}^1)$*](https://arxiv.org/pdf/2509.06037v1), arXiv:2509.06037v1 (2025), §2.1, p. 3 and
the proof of Proposition 3, pp. 5–6, describe the hyperspace and the arcs; the marked coordinate
formula is derived here. -/
theorem disk_model : ∃ e : C₁ ≃ₜ D, ∀ c r,
    (e (arc c r)).val = (1-2*(r : ℝ)) • (c.toCircle : ℂ) := by
  let a := fun p : T × R ↦ arc p.1 p.2
  have aq : IsQuotientMap a := arc_cont.isClosedMap.isQuotientMap arc_cont covers
  let g := polar ∘ surjInv covers
  have comm (p : T × R) : g (a p) = polar p :=
    (polar_eq _ _).mpr (rightInverse_surjInv covers (a p))
  have hc : Continuous g := aq.continuous_iff.mpr (by
    rw [show g ∘ a = polar from funext comm]; exact polar_cont)
  have inj : Injective g := by
    intro x y h; obtain ⟨p,rfl⟩ := covers x; obtain ⟨v,rfl⟩ := covers y
    exact (polar_eq p v).mp ((comm p).symm.trans (h.trans (comm v)))
  have onto : Surjective g := fun z ↦ by obtain ⟨p,rfl⟩ := polar_onto z; exact ⟨a p,comm p⟩
  have : CompactSpace C₁ := covers.compactSpace arc_cont
  exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨inj,onto⟩),fun c r ↦
    congrArg Subtype.val (comm (c,r))⟩

/-- **Recovering an arc from its distances to singletons.**

The Hausdorff distance from the arc of center $c$ and radius $r$ to the singleton $\{x\}$
is $\min(d(c,x)+r,1/2)$. The minimum of this profile is $r$. If $r<1/2$, only $x=c$
attains it. For the whole circle the profile is constant.

Source: Metric readout derived here for the geodesic circle. M. Đorić and J. Katić, [*Polynomial
entropy of induced homeomorphisms on $C(\mathbb{S}^1)$*](https://arxiv.org/pdf/2509.06037v1),
arXiv:2509.06037v1 (2025), §2.1, p. 3, give the Hausdorff hyperspace convention, not this recovery
formula. -/
theorem singleton_profile (c : T) (r : R) :
    let p := fun x : T ↦ dist (arc c r).val ({x} : NonemptyCompacts T)
    (∀ x, p x = min (dist c x + r) (1/2)) ∧ IsLeast (range p) (r : ℝ) ∧
      ∀ x, p x = r ↔ x = c ∨ (r : ℝ) = 1/2 := by
  dsimp only
  have formula (x : T) : dist (arc c r).val ({x} : NonemptyCompacts T) =
      min (dist c x + r) (1/2) := by
    change hausdorffDist (closedBall c (r : ℝ)) {x} = _
    have hh := arc_distance c x r (⟨0,by norm_num,by norm_num⟩ : R)
    simpa only [closedBall_zero, sub_zero, abs_of_nonneg r.prop.1, min_eq_right r.prop.1] using hh
  refine ⟨formula,⟨⟨c,?_⟩,?_⟩,?_⟩
  · simpa only [dist_self,zero_add,min_eq_left r.prop.2] using formula c
  · rintro _ ⟨x,rfl⟩; dsimp only; rw [formula]
    exact le_min (le_add_of_nonneg_left dist_nonneg) r.prop.2
  · intro x; rw [formula]; constructor
    · intro h; rcases le_total (dist c x + r) (1/2) with lo | hi
      · rw [min_eq_left lo] at h; exact Or.inl (dist_eq_zero.mp (by linarith : dist c x = 0)).symm
      · exact Or.inr ((min_eq_right hi).symm.trans h).symm
    · rintro (rfl | h)
      · rw [dist_self,zero_add,min_eq_left r.prop.2]
      · rw [h,min_eq_right (le_add_of_nonneg_left dist_nonneg)]

end CircleContinuum
