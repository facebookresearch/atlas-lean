/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Constructions.AffineLineSpace.Coordinates
public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic

/-!
# Homogeneous coefficients of affine line equations
-/

public noncomputable section
open Set Metric Complex Function Projectivization NormedSpace
open scoped LinearAlgebra.Projectivization
namespace Topology.AffineLineSpace
local notation "V" => ℂ × ℝ
local notation "P" => ℙ ℝ V
local notation "Lines" => {A : AffineSubspace ℝ ℂ //
  Module.finrank ℝ (AffineSubspace.direction A) = 1}
attribute [local instance] lineTopology

@[expose]
def missing : P := mk ℝ ((0 : ℂ), (1 : ℝ)) (by simp)
local notation "U" => ((Set.singleton missing)ᶜ : Set P)

lemma not_missing (v : V) (hv : v ≠ 0) : mk ℝ v hv ≠ missing ↔ v.1 ≠ 0 := by
  apply not_congr; rw [missing, mk_eq_mk_iff']; constructor
  · rintro ⟨r, hr⟩; exact (congrArg Prod.fst hr).symm.trans (smul_zero r)
  · intro h; exact ⟨v.2, Prod.ext (by simpa using h.symm) (by simp)⟩

@[expose]
def coeff (p : Circle × ℝ) : U :=
  ⟨mk ℝ ((p.1:ℂ), -p.2) (fun h => Circle.coe_ne_zero _ (congrArg Prod.fst h)),
    (not_missing ..).mpr (Circle.coe_ne_zero _)⟩

private lemma cont_coeff : Continuous coeff := by
  unfold coeff; apply Continuous.subtype_mk; apply continuous_mk
  exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd.neg

lemma coeff_eq (u v : Circle) (t s : ℝ) : coeff (u, t) = coeff (v, s) ↔
    (v = u ∧ s = t) ∨ (v = -u ∧ s = -t) := by
  rw [Subtype.ext_iff]; change mk ℝ _ _ = mk ℝ _ _ ↔ _; rw [mk_eq_mk_iff']
  constructor
  · rintro ⟨a, h⟩
    have hu : a • (v : ℂ) = u := congrArg Prod.fst h
    have ht : a * -s = -t := congrArg Prod.snd h
    have hn := congrArg norm hu
    simp only [norm_smul, Real.norm_eq_abs, Circle.norm_coe, mul_one] at hn
    rcases abs_eq_abs.mp (show |a| = |(1 : ℝ)| by simpa using hn) with e | e <;> subst a
    · exact Or.inl ⟨Subtype.ext (by simpa using hu), by linarith⟩
    · right; refine ⟨Subtype.ext ?_, by linarith⟩; simp only [neg_one_smul] at hu
      simpa only [Circle.coe_neg] using neg_eq_iff_eq_neg.mp hu
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨1, one_smul ..⟩
    · exact ⟨-1, Prod.ext (by simp) (by simp)⟩

private abbrev N := (mk' ℝ : {v : V // v ≠ 0} → P) ⁻¹' U
private lemma normal_ne (v : N) : v.val.val.1 ≠ 0 := (not_missing ..).mp v.property
private def unitNormal (v : N) : Circle :=
  ⟨NormedSpace.normalize v.val.val.1, mem_sphere_zero_iff_norm.mpr (norm_normalize (normal_ne v))⟩
private def parameters (v : N) : Circle × ℝ := (unitNormal v, -v.val.val.2 / ‖v.val.val.1‖)
private lemma cont_params : Continuous parameters := by
  have cv : Continuous (fun v : N => v.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hn := fun v : N => norm_ne_zero_iff.mpr (normal_ne v)
  exact (((cv.fst.norm.inv₀ hn).smul cv.fst).subtype_mk _).prodMk (cv.snd.neg.div cv.fst.norm hn)

lemma coeff_quotient : IsQuotientMap coeff := by
  apply IsQuotientMap.of_comp cont_params cont_coeff
  have e : coeff ∘ parameters = (U).restrictPreimage (mk' ℝ) := by
    funext v; apply Subtype.ext; apply (mk_eq_mk_iff' ..).mpr
    refine ⟨‖v.val.val.1‖⁻¹, Prod.ext rfl ?_⟩
    change ‖v.val.val.1‖⁻¹ * v.val.val.2 = -(-v.val.val.2 / ‖v.val.val.1‖); ring
  rw [e]; exact isQuotientMap_mk'.restrictPreimage_isOpen isClosed_singleton.isOpen_compl

/-- **The space of affine lines in the plane is a punctured real projective plane.**
With the normal-equation quotient topology, real affine lines in $\mathbb C$ are homeomorphic
to the real projectivization of $\mathbb C\times\mathbb R$ minus the point $[0:0:1]$.
The line with unit normal $u$ and signed offset $t$ has homogeneous coefficients
$[\operatorname{Re}u:\operatorname{Im}u:-t]$.

Source: Posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§23, Problem 23.1(a), printed p. 128. The marked coefficient formula is derived here. -/
def projective : Lines ≃ₜ U :=
  let f : C(Circle × ℝ, Lines) := ⟨normalLine, normal_quotient.continuous⟩
  let g : C(Circle × ℝ, U) := ⟨coeff, cont_coeff⟩
  (IsQuotientMap.homeomorph (f := f) normal_quotient).symm.trans <|
    (Homeomorph.Quotient.congrRight (r := Setoid.ker f) (r' := Setoid.ker g) fun ⟨u, t⟩ ⟨v, s⟩ =>
      (same_line u v t s).trans (coeff_eq u v t s).symm).trans
        (IsQuotientMap.homeomorph (f := g) coeff_quotient)

lemma projective_read (p : Circle × ℝ) : projective (normalLine p) = coeff p := by
  let f : C(Circle × ℝ, Lines) := ⟨normalLine, normal_quotient.continuous⟩
  let e := IsQuotientMap.homeomorph (f := f) normal_quotient
  change projective (e (Quotient.mk _ p)) = _
  simp only [projective, Homeomorph.trans_apply, e, f, Homeomorph.symm_apply_apply]; rfl

open scoped ComplexConjugate in
lemma coefficient_incidence (A : Lines) (v : V) (hv : v ≠ 0)
    (he : mk ℝ v hv = (projective A).val) (z : ℂ) :
    z ∈ A.val ↔ (conj v.1 * z).re + v.2 = 0 := by
  obtain ⟨⟨u,t⟩,rfl⟩ := onto_lines A; rw [projective_read] at he
  obtain ⟨r,hr⟩ := (mk_eq_mk_iff ℝ ..).mp he
  rw [incidence]; rw [← hr]
  change _ ↔ (conj ((r.val : ℂ) * (u : ℂ)) * z).re + r.val * (-t) = 0
  have hz : (conj (u : ℂ)) * z = z / u := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, div_eq_mul_inv, mul_comm]
  rw [map_mul, conj_ofReal, mul_assoc, hz, re_ofReal_mul]
  constructor
  · intro h; rw [h]; ring
  · intro h; have eq : r.val * ((z / (u : ℂ)).re - t) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left r.ne_zero)

end Topology.AffineLineSpace
