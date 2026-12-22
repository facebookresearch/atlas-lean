/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.EquatorialAntipodes
public import MathlibExt.Topology.Algebra.Projectivization
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import Mathlib.Data.ZMod.Basic
import MathlibExt.Topology.Hurewicz
import MathlibExt.Topology.Homotopy.SphereSimplyConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Analysis.Normed.Module.Ball.Action
import MathlibExt.Topology.Sphere.StandardCover
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic

/-! # A projective hemisphere of the equatorial quotient -/
noncomputable section
open Set Metric Topology Function Projectivization AlgebraicTopology
open scoped LinearAlgebra.Projectivization
namespace EquatorialAntipodes

local notation "E" d => EuclideanSpace ℝ (Fin (d + 1))
local notation "S" d => sphere (0 : E d) 1
local notation "P" d => ℙ ℝ (Fin (d + 1) → ℝ)

private lemma nz (d : ℕ) (z : S d) : z.val.ofLp ≠ 0 := by
  intro h; exact ne_zero_of_mem_unit_sphere z (by ext i; exact congrFun h i)
private def line (d : ℕ) : C(S d, P d) :=
  ⟨fun z ↦ mk ℝ z.val.ofLp (nz d z), continuous_mk (by fun_prop) _⟩
private lemma line_eq (d : ℕ) (x y : S d) : line d x = line d y ↔ x = y ∨ x = -y := by
  change mk ℝ _ _ = mk ℝ _ _ ↔ _
  rw [mk_eq_mk_iff']; constructor
  · rintro ⟨r, h⟩; have e : r • y.val = x.val := by ext i; exact congrFun h i
    have hh := congrArg norm e
    rw [norm_smul, mem_sphere_zero_iff_norm.mp y.2, mem_sphere_zero_iff_norm.mp x.2, mul_one] at hh
    rcases (abs_eq zero_le_one).mp hh with rfl | rfl
    · exact Or.inl (Subtype.ext (e.symm.trans (one_smul ℝ _)))
    · exact Or.inr (Subtype.ext (e.symm.trans (neg_one_smul ℝ _)))
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul ℝ _⟩
    · exact ⟨-1, neg_one_smul ℝ _⟩
private lemma lineQ (d : ℕ) : IsQuotientMap (line d) := by
  apply IsQuotientMap.of_surjective_continuous _ (line d).continuous
  intro p; let v := WithLp.toLp 2 p.rep
  have ne : v ≠ (0 : E d) := by intro e; exact p.rep_ne_zero (congrArg WithLp.ofLp e)
  let x : S d := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)])⟩
  exact ⟨x, ((mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖v‖⁻¹, rfl⟩).trans (mk_rep p)⟩

private lemma signs (r : sphere (0 : ℝ) 1) : r = 1 ∨ r = -1 :=
  ((abs_eq zero_le_one).mp (mem_sphere_zero_iff_norm.mp r.2)).imp Subtype.ext Subtype.ext
private lemma line_cover (d : ℕ) : IsQuotientCoveringMap (line d) (sphere (0 : ℝ) 1) where
  __ := lineQ d
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := by
    intro x y; rw [line_eq]; constructor
    · rintro (rfl | rfl)
      · exact ⟨1, one_smul _ _⟩
      · exact ⟨-1, Subtype.ext (neg_one_smul ℝ _)⟩
    · rintro ⟨r, e⟩; rcases signs r with rfl | rfl
      · exact Or.inl (e.symm.trans (one_smul _ _))
      · exact Or.inr (e.symm.trans (Subtype.ext (neg_one_smul ℝ _)))
  disjoint x := by
    obtain ⟨U, W, ou, ow, hx, hm, disj⟩ := t2_separation (ne_neg_of_mem_unit_sphere ℝ x)
    refine ⟨U ∩ (fun v : S d ↦ -v) ⁻¹' W, (ou.inter (ow.preimage continuous_neg)).mem_nhds
      ⟨hx, hm⟩, ?_⟩
    intro r h; rcases signs r with e|rfl
    · exact e
    · obtain ⟨_, ⟨v, hv, rfl⟩, hs⟩ := h
      have e : (-1 : sphere (0 : ℝ) 1) • v = -v := Subtype.ext (neg_one_smul ℝ _)
      have hu : -v ∈ U := by rw [← e]; exact hs.1
      exact (Set.disjoint_left.mp disj hu hv.2).elim

public theorem projective_first (d : ℕ) (hd : 2 ≤ d) :
    Nonempty (singularHomologyℤ 1 (TopCat.of (P d)) ≃+ ZMod 2) := by
  have : SimplyConnectedSpace (S d) :=
    simplyConnectedSpace_sphere_of_three_le_finrank (by simp; omega)
  let x := AlgebraicTopology.northPt d
  let p := line d x
  let e := (line_cover d).fundamentalGroupEquiv (x := p) (⟨x, rfl⟩ : line d ⁻¹' {p})
  have c : Nat.card (sphere (0 : ℝ) 1) = 2 := by
    change (sphere (0 : ℝ) 1).ncard = 2
    rw [Real.sphere_eq_pair _ zero_le_one, Set.ncard_pair (by norm_num)]
  let g : sphere (0 : ℝ) 1 ≃* Multiplicative (ZMod 2) :=
    mulEquivOfPrimeCardEq c (show Nat.card (ZMod 2) = 2 by simp)
  let a := e.trans (MulOpposite.opMulEquiv.symm.trans g)
  obtain ⟨H⟩ :=
    MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz.hurewicz_h1_abelianization (P d) p
  let eAb := a.abelianizationCongr.trans Group.Abelianization.equivOfComm.symm
  exact ⟨H.symm.trans eAb.toAdditive⟩

private lemma ht_neg (d : ℕ) (x : S d) : height d (-x) = -height d x := by
  simp only [height_apply]; rfl
private def upperChoice (d : ℕ) : C(S d, Space d) :=
  ⟨fun x ↦ if 0 ≤ height d x then project d x else project d (-x),
    (project d).continuous.if_le ((project d).continuous.comp continuous_neg) continuous_const
      (height d).continuous (fun x eq ↦ (project_eq d x (-x)).mpr (Or.inr ⟨eq.symm, rfl⟩))⟩
private lemma choice_neg (d : ℕ) (x : S d) : upperChoice d (-x) = upperChoice d x := by
  change (if 0 ≤ height d (-x) then _ else _) = if 0 ≤ height d x then _ else _
  rw [ht_neg, neg_neg]; split_ifs with h k k
  · apply (project_eq ..).mpr; right; exact ⟨by rw [ht_neg]; linarith, (neg_neg x).symm⟩
  · rfl
  · rfl
  · exfalso; linarith
private lemma choice_ok (d : ℕ) : FactorsThrough (upperChoice d) (line d) := by
  intro x y eq; rcases (line_eq d x y).mp eq with rfl | rfl
  · rfl
  · exact choice_neg ..

public def hemisphere (d : ℕ) : C(P d, Space d) := (lineQ d).lift (upperChoice d) (choice_ok d)
private lemma hemisphere_at (d : ℕ) (x : S d) : hemisphere d (line d x) = upperChoice d x :=
  DFunLike.congr_fun ((lineQ d).lift_comp (upperChoice d) (choice_ok d)) x
private lemma forget_ok (d : ℕ) : FactorsThrough (line d) (project d) := by
  intro x y e; rcases (project_eq ..).mp e with rfl | ⟨_, rfl⟩
  · rfl
  · exact (line_eq ..).mpr (Or.inr (neg_neg x).symm)
public def forgetSide (d : ℕ) : C(Space d, P d) := (quotient_map d).lift (line d) (forget_ok d)
private lemma forget_at (d : ℕ) (x : S d) : forgetSide d (project d x) = line d x :=
  DFunLike.congr_fun ((quotient_map d).lift_comp (line d) (forget_ok d)) x

public theorem forgetSide_project (d : ℕ) (x : S d) (hx : x.val.ofLp ≠ 0) :
    forgetSide d (project d x) = mk ℝ x.val.ofLp hx := forget_at d x

public theorem hemisphere_mk (d : ℕ) (x : S d) (hx : x.val.ofLp ≠ 0) :
    hemisphere d (mk ℝ x.val.ofLp hx) = if 0 ≤ height d x then project d x else project d (-x) :=
  hemisphere_at d x

/-- **The upper projective hemisphere is a retract of the equatorial quotient.**
The inclusion takes a real line to the class of a unit representative with nonnegative
last coordinate. Its image is precisely the set of nonnegative heights, and sending each
sphere point to its line gives a left inverse after taking the equatorial quotient.

Source: Derived for the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 10, p. 156. -/
public theorem projective_hemisphere (d : ℕ) : IsEmbedding (hemisphere d) ∧
    LeftInverse (forgetSide d) (hemisphere d) ∧ range (hemisphere d) =
      {x | 0 ≤ quotientHeight d x} := by
  have left : LeftInverse (forgetSide d) (hemisphere d) := by
    intro p; obtain ⟨z, rfl⟩ := (lineQ d).surjective p; rw [hemisphere_at]
    change forgetSide d (if 0 ≤ height d z then _ else _) = _; split_ifs
    · exact forget_at ..
    · exact (forget_at ..).trans ((line_eq ..).mpr (Or.inr rfl))
  refine ⟨IsEmbedding.of_comp (hemisphere d).continuous (forgetSide d).continuous
    (show IsEmbedding (forgetSide d ∘ hemisphere d) from left.comp_eq_id ▸ IsEmbedding.id), left,
      ?_⟩
  ext z; constructor
  · rintro ⟨p, rfl⟩; obtain ⟨v, rfl⟩ := (lineQ d).surjective p; rw [hemisphere_at]
    change 0 ≤ quotientHeight d (if 0 ≤ height d v then _ else _); split_ifs with h
    · exact (quotientHeight_project ..).symm ▸ h
    · rw [quotientHeight_project, ht_neg]; linarith
  · intro hz; obtain ⟨v, rfl⟩ := (quotient_map d).surjective z
    have h : 0 ≤ height d v := (quotientHeight_project d v) ▸ hz
    exact ⟨line d v, (hemisphere_at ..).trans (ite_eq_left h)⟩

end EquatorialAntipodes
end
