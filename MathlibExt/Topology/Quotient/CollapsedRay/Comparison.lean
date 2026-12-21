/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.CollapsedRay.Obstruction
import MathlibExt.Analysis.Complex.DiskToUpperHalfPlaneCayley
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic

/-!
# The reciprocal-height chart and its marked extension to the collapsed ray
-/

public noncomputable section
open Set Filter Metric Complex Function Topology
namespace Topology.CollapsedPlaneRay

local notation "H" => Subtype (fun z : ℂ => 0 < Complex.im z)
local notation "D" => Subtype (fun z : ℂ => z ∈ ball (0 : ℂ) 1)

private def phi (z : ℂ) := I * (1-z) / (1+z)
private def psi (w : ℂ) := (I-w)/(I+w)
private lemma bij : BijOn phi (ball (0 : ℂ) 1) {z | 0 < z.im} :=
  MathlibExt.Analysis.Complex.DiskToUpperHalfPlaneCayleyWanted.bijOn_cayley_ball_upperHalfPlane
    _ rfl

private lemma dne (z : D) : 1 + z.val ≠ 0 := UnitDisc.one_add_coe_ne_zero z
private lemma hne (w : H) : I + w.val ≠ 0 := by
  intro h; have e := congrArg Complex.im h; simp at e; linarith [w.property]
private lemma left_read (z : D) : psi (phi z) = z := by
  have d := dne z; have h := hne (⟨phi z,bij.mapsTo z.property⟩ : H)
  change I + phi z ≠ 0 at h
  apply (div_eq_iff h).mpr; unfold phi; field_simp; ring

private def cayley : D ≃ₜ H where
  toFun z := ⟨phi z, bij.mapsTo z.property⟩
  invFun w := ⟨psi w, by
    obtain ⟨z,hz,e⟩ := bij.surjOn w.property; rw [← e,left_read ⟨z,hz⟩]; exact hz⟩
  left_inv z := Subtype.ext (left_read z)
  right_inv w := by
    apply Subtype.ext; change phi (psi w) = w
    obtain ⟨z,hz,e⟩ := bij.surjOn w.property; rw [← e,left_read ⟨z,hz⟩]
  continuous_toFun := by apply Continuous.subtype_mk; unfold phi; fun_prop (disch := exact dne)
  continuous_invFun := by apply Continuous.subtype_mk; unfold psi; fun_prop (disch := exact hne)

private def flip : H ≃ₜ H where
  toFun w := ⟨⟨w.val.re, w.val.im⁻¹⟩, inv_pos.mpr w.property⟩
  invFun w := ⟨⟨w.val.re, w.val.im⁻¹⟩, inv_pos.mpr w.property⟩
  left_inv w := by apply Subtype.ext; apply Complex.ext <;> simp
  right_inv w := by apply Subtype.ext; apply Complex.ext <;> simp
  continuous_toFun := by
    apply Continuous.subtype_mk; simp only [Complex.mk_eq_add_mul_I]
    fun_prop (disch := exact fun w : H => w.property.ne')
  continuous_invFun := by
    apply Continuous.subtype_mk; simp only [Complex.mk_eq_add_mul_I]
    fun_prop (disch := exact fun w : H => w.property.ne')

private def rotate : D ≃ₜ D :=
  (rotation (⟨-I, by simp [Submonoid.unitSphere]⟩ : Circle)).toHomeomorph.subtype (fun z ↦ by
    change z ∈ ball (0 : ℂ) 1 ↔ -I * z ∈ ball 0 1
    simp)

/-- **Interior chart.** A homeomorphism from the open upper half-plane onto the open unit disk:
$x+iy\mapsto x+iy^{-1}$, then the inverse Cayley map onto the disk, then multiplication by $-i$. -/
def interior_chart : H ≃ₜ D := flip.trans (cayley.symm.trans rotate)

lemma interior_read (p : H) :
    let w : ℂ := ⟨p.val.re, p.val.im⁻¹⟩
    (interior_chart p).val = -I * ((I-w)/(I+w)) := by rfl

private def den (p : half) : ℂ := (p.val.re : ℂ) * p.val.im + I * (1 + (p.val.im : ℂ))

private lemma den_ne (p : half) : den p ≠ 0 := by
  intro h; have e := congrArg Complex.im h
  simp [den] at e; linarith [show 0 ≤ p.val.im from p.property]

/-- **Disk value of a half-plane point.** With $x=\operatorname{Re}p$ and
$y=\operatorname{Im}p$, the complex number $i\bigl(1-2iy/(xy+i(1+y))\bigr)$. -/
def disk_value (p : half) : ℂ := I * (1 - 2 * I * (p.val.im : ℂ) / den p)

lemma value_zero (p : half) (h : p.val.im = 0) : disk_value p = I := by simp [disk_value,h]

lemma value_inside (p : half) (h : 0 < p.val.im) :
    disk_value p = (interior_chart ⟨p.val,h⟩).val := by
  rw [interior_read]; dsimp only; rw [Complex.mk_eq_add_mul_I, Complex.ofReal_inv]
  let x : ℂ := p.val.re; let y : ℂ := p.val.im
  have yn : y ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
  have d : den p = x*y + I*(1+y) := rfl
  change I * (1 - 2*I*y / den p) = -I * ((I-(x+y⁻¹*I))/(I+(x+y⁻¹*I)))
  have dn := den_ne p; rw [d] at dn ⊢
  rw [← mul_div_mul_right (I - (x + y⁻¹*I)) (I + (x + y⁻¹*I)) yn]
  have cancel : y⁻¹ * I * y = I := by rw [mul_right_comm, inv_mul_cancel₀ yn, one_mul]
  have bot : (I + (x + y⁻¹*I))*y = x*y+I*(1+y) := by simp only [add_mul,cancel]; ring
  have top : (I - (x + y⁻¹*I))*y = I*y - x*y - I := by simp only [sub_mul, add_mul, cancel]; ring
  rw [bot, top, one_sub_div dn, ← mul_div_assoc, ← mul_div_assoc]; congr 1; ring

private lemma continuous_value : Continuous disk_value := by
  unfold disk_value; apply Continuous.mul continuous_const
  apply Continuous.sub continuous_const; apply Continuous.div₀ _ _ den_ne
  · fun_prop
  · unfold den; fun_prop

private lemma in_target (p : half) : disk_value p ∈ candidate := by
  rcases eq_or_lt_of_le (show 0 ≤ p.val.im from p.property) with eq | lt
  · exact Or.inr (value_zero p eq.symm)
  · exact Or.inl (value_inside p lt ▸ (interior_chart ⟨p.val,lt⟩).property)

private def pointMap : C(half, Quotient (identify ray)) := ⟨point, point_quotient.continuous⟩

private def rawMap : C(half, candidate) :=
  ⟨fun p => ⟨disk_value p, in_target p⟩, continuous_value.subtype_mk _⟩

private lemma factors : FactorsThrough rawMap pointMap := by
  intro p p' eq; apply Subtype.ext; rcases (point_eq p p').mp eq with rfl | ⟨a,b⟩
  · rfl
  · exact (value_zero p a).trans (value_zero p' b).symm

/-- **A continuous comparison map from the ray quotient to the disk with one boundary point.**
There is a continuous map to the open disk plus $i$ that sends the collapsed ray to $i$. On the
interior half-plane coordinates it is reciprocal height followed by the rotated Cayley chart.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks whether the ray quotient is homeomorphic to the indicated subspace. -/
def comparison : C(Quotient (identify ray), candidate) :=
  IsQuotientMap.lift (f := pointMap) point_quotient rawMap factors

lemma comparison_read (p : half) : (comparison (point p)).val = disk_value p := by
  exact congrArg Subtype.val (DFunLike.congr_fun
    (IsQuotientMap.lift_comp (f := pointMap) point_quotient rawMap factors) p)

lemma comparison_tip : (comparison tip).val = I := (comparison_read _).trans (value_zero _ rfl)

end Topology.CollapsedPlaneRay
