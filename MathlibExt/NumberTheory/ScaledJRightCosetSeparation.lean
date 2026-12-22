/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.JFunctionCosetNormalForm
public import MathlibExt.NumberTheory.ModularForms.JInvariantSurjective
import Mathlib.Tactic

/-!
# Separating conjugates of the scaled modular invariant

The triangular normal forms from the coset classification have positive diagonal entries
and a reduced upper-right entry. A nonquadratic argument turns a fractional-linear
identity at a single point into three coefficient identities over the integers.
-/

namespace MetaMathlibExt
open WLight Matrix CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane

private lemma upper {a b d : ℤ} (ha : 0 < (a : ℝ)) (hd : 0 < (d : ℝ)) (z : ℍ) :
    ((ModularForm.upperTriangularGL a b d (mul_pos ha hd).ne' • z : ℍ) : ℂ) =
      ((a:ℂ)*z+b)/d := by
  have pos : 0 < (Matrix.GeneralLinearGroup.det
      (ModularForm.upperTriangularGL a b d (mul_pos ha hd).ne') : ℝ) := by
    simp [ModularForm.upperTriangularGL,Matrix.GeneralLinearGroup.mkOfDetNeZero,
      Matrix.det_fin_two_of,mul_pos ha hd]
  rw [coe_smul_of_det_pos pos]
  simp [num,denom,ModularForm.upperTriangularGL,Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- **At a nonquadratic argument the values of the scaled j-function separate right cosets.**
Fix $N\ge1$ and $\tau$ in the upper half-plane not quadratic over $\mathbb Q$. For
$\gamma,\gamma'\in\mathrm{SL}_2(\mathbb Z)$, $j(N\gamma\tau)=j(N\gamma'\tau)$ holds exactly when
$\Gamma_0(N)\gamma=\Gamma_0(N)\gamma'$, and then $\tau\mapsto j(N\gamma\tau)$ and $\tau\mapsto
j(N\gamma'\tau)$ are the same function. Separation at CM points is not asserted.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 20,
Theorems 20.13–14 and proof, pp. 6–7, <https://math.mit.edu/classes/18.783/2019/LectureNotes20.pdf#page=6>.
The nonquadratic-argument formulation is derived here; the coset normal form and the fact
that $j$ separates $\mathrm{SL}_2(\mathbb Z)$-orbits are taken as known. -/
public theorem scaled_j_at_nonquadratic_argument_separates_gamma_zero_right_cosets
    (N : ℕ) [NeZero N] (γ δ : SL(2, ℤ)) (z : ℍ)
    (nonquad : ∀ a b c : ℤ, (a : ℂ) * z ^ 2 + b * (z : ℂ) + c = 0 →
      a = 0 ∧ b = 0 ∧ c = 0) :
    let J (g : SL(2, ℤ)) (τ : ℍ) := jFunction (ModularForm.heckeDiagMatrix N • (g • τ))
    (J γ z = J δ z ↔ γ * δ⁻¹ ∈ Gamma0 N) ∧ (J γ = J δ ↔ γ * δ⁻¹ ∈ Gamma0 N) := by
  classical
  intro J
  obtain ⟨a,b,d,ha,hd,M,hN,hj⟩ := exists_jFunction_heckeDiagMatrix_smul_eq N γ
  obtain ⟨A,B,D,hA,hD,M',hN',hj'⟩ := exists_jFunction_heckeDiagMatrix_smul_eq N δ
  let C := gamma0RightCosetsEquiv N
  let g := Quotient.mk (QuotientGroup.rightRel (Gamma0 N)) γ
  let k := Quotient.mk (QuotientGroup.rightRel (Gamma0 N)) δ
  have rel : γ*δ⁻¹∈Gamma0 N ↔ g=k := by
    rw [←QuotientGroup.rightRel_apply]
    exact ⟨fun h ↦ (Quotient.sound h).symm,fun h ↦ Quotient.exact h.symm⟩
  have vals : g=k → J γ=J δ := by
    intro h
    have E : (!![a,b;0,d] : Matrix (Fin 2) (Fin 2) ℤ)=!![A,B;0,D] :=
      M.symm.trans ((congrArg (fun j ↦ ((C j).1)) h).trans M')
    have aA : a=A := congrFun (congrFun E 0) 0; have bB : b=B := congrFun (congrFun E 0) 1
    have dD : d=D := congrFun (congrFun E 1) 1
    subst A; subst B; subst D; funext τ; exact (hj τ).trans (hj' τ).symm
  have atZ : J γ z=J δ z → g=k := by
    intro eq
    let w := ModularForm.upperTriangularGL a b d (mul_pos ha hd).ne' • z
    let W := ModularForm.upperTriangularGL A B D (mul_pos hA hD).ne' • z
    obtain ⟨h,hh⟩ := (jFunction_eq_iff w W).mp (((hj z).symm.trans eq).trans (hj' z))
    let r := h 0 0; let s := h 0 1; let t := h 1 0; let v := h 1 1
    have det : r*v-s*t=1 := by simpa only [det_fin_two] using h.det_coe
    have den : (t:ℂ)*w+v≠0 := by simpa [t,v,denom] using denom_ne_zero h w
    have hfrac := congrArg (fun u : ℍ ↦ (u:ℂ)) hh
    rw [coe_specialLinearGroup_apply] at hfrac
    change (W:ℂ)=((r:ℂ)*w+s)/((t:ℂ)*w+v) at hfrac
    have cross := (eq_div_iff den).mp hfrac
    rw [show (w:ℂ)=((a:ℂ)*z+b)/d from upper ha hd z,
      show (W:ℂ)=((A:ℂ)*z+B)/D from upper hA hD z] at cross
    have dc : (d:ℂ)≠0 := by exact_mod_cast (show d≠0 by exact_mod_cast hd.ne')
    have Dc : (D:ℂ)≠0 := by exact_mod_cast (show D≠0 by exact_mod_cast hD.ne')
    field_simp at cross
    obtain ⟨q2,q1,q0⟩ := nonquad (A*t*a) (A*(t*b+v*d)+B*t*a-D*r*a)
      (B*(t*b+v*d)-D*(r*b+s*d)) (by push_cast; linear_combination cross)
    have an : a≠0 := by exact_mod_cast ha.ne'
    have An : A≠0 := by exact_mod_cast hA.ne'
    have tz : t=0 := by simpa [an,An] using q2
    rw [tz] at det q1 q0; simp only [mul_zero,zero_mul,zero_add,add_zero,sub_zero] at det q1 q0
    have rv : r=v ∧ (v=1 ∨ v= -1) := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp det with h|h <;> omega
    have ad : A*d=D*a := by rcases rv.2 with e|e <;> rw [rv.1,e] at q1 <;> linarith
    have dd : d=D := by
      have H : A*(d^2-D^2)=0 := by linear_combination d*ad+D*(hN-hN')
      have sq := (mul_eq_zero.mp H).resolve_left An
      have dp : 0<d := by exact_mod_cast hd
      have Dp : 0<D := by exact_mod_cast hD
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp sq) with e|e <;> omega
    subst D
    have aa := mul_right_cancel₀ (show d≠0 by exact_mod_cast hd.ne') (hN'.trans hN.symm)
    subst A
    have bounds (g : SL(2,ℤ)) {x y w : ℤ}
        (e : (gamma0RightCosetsEquiv N (Quotient.mk _ g)).1=!![x,y;0,w]) : 0≤y ∧ y<w := by
      have H := mem_modularPolynomialReps.mp (gamma0RightCosetsEquiv N (Quotient.mk _ g)).2
      rw [e] at H; exact ⟨H.2.2.1,H.2.2.2.1⟩
    obtain ⟨b0,bd⟩ := bounds γ M; obtain ⟨B0,Bd⟩ := bounds δ M'
    have mul : d*(B*v-r*b-s*d)=0 := by linear_combination q0
    have diff := (mul_eq_zero.mp mul).resolve_left (show d≠0 by exact_mod_cast hd.ne')
    have dz : d ∣ B-b := by
      rcases rv.2 with e|e <;> rw [rv.1,e] at diff
      · exact ⟨s,by linear_combination diff⟩
      · exact ⟨-s,by linear_combination -diff⟩
    have bb := Int.modEq_iff_dvd.mpr dz
    have eqb : b=B := by
      change b%d=B%d at bb; rwa [Int.emod_eq_of_lt b0 bd,Int.emod_eq_of_lt B0 Bd] at bb
    subst B; apply C.injective; exact Subtype.ext (M.trans M'.symm)
  exact ⟨⟨fun h ↦ rel.mpr (atZ h),fun h ↦ congrFun (vals (rel.mp h)) z⟩,
    ⟨fun h ↦ rel.mpr (atZ (congrFun h z)),fun h ↦ vals (rel.mp h)⟩⟩

end MetaMathlibExt
