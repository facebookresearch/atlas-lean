/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Private calibration of an anchored collision channel

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent collision comparisons, p. 180. Vadhan counts collisions between independent
samples. A third, anchored query is read with its own gain and conditional pedestal in this
observation model.
-/

@[expose] public section
namespace MathlibExt.Probability.PrivateAnchorTripleCollisionSpectra
open Matrix Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Pair agreement and an affine triple-agreement meter anchored at one row.**
On finite square tables of query rows and answer labels, sample independently
from each named row. The first matrix counts pair agreement. Once the pair
agrees, its common label is matched against a further sample from row $o$;
the second matrix scales the triple mass by $g$ and adds $b$ times the pair
mass. This accounts for a pedestal conditional on the pair agreeing. The
formulas also apply to signed real rows of sum one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent collision comparisons, p. 180. Vadhan uses agreement of independent draws. The
private gain and conditional pedestal on a third query from a named row are defined here. -/
noncomputable def tables (P : Matrix I I ℝ) (o : I) (g b : ℝ) :=
  (P*Pᵀ,P*diagonal (fun j ↦ g*P o j+b)*Pᵀ)

/-- **An internal anchor calibrates its own meter and tolerates double eigenvalues.**
Both finite square real tables have row sums one. The reference is invertible
and its named anchor row takes at least two different values; the reference
gain is positive, and both pedestals and the rival gain are arbitrary. Equal observations determine
gain and pedestal without any externally named anchor masses. If every anchor
value occurs on at most two labels, the tables differ only by a permutation of
all columns. Such a common relabeling always preserves the two recorded matrices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, independent collision comparisons, p. 180. Vadhan interprets collisions probabilistically.
Private calibration and recovery in the presence of tied weights for an internal anchor are
proved here. -/
theorem identify (P Q : Matrix I I ℝ) (o a b : I) (g f G F : ℝ) (pg : 0 < g)
    (inv : IsUnit P.det) (pr : P *ᵥ 1 = 1) (qr : Q *ᵥ 1 = 1) (sep : P o a ≠ P o b) :
    let sparse := ∀ i j k,P o i=P o j → P o i=P o k → i=j ∨ i=k ∨ j=k
    let perm := ∃ σ : I ≃ I,∀ i j,Q i j=P i (σ j)
    (tables P o g f=tables Q o G F → g=G ∧ f=F ∧ (sparse → perm)) ∧
      (g=G → f=F → perm → tables P o g f=tables Q o G F) := by
  classical
  intro sparse perm
  constructor
  · intro obs; let U := P⁻¹*Q; let d := fun j ↦ g*P o j+f; let D := fun j ↦ G*Q o j+F
    have li := nonsing_inv_mul P inv; have ri := mul_nonsing_inv P inv
    have fac : P*U=Q := by dsimp only [U]; rw [←mul_assoc,ri,one_mul]
    have cancel (X Y : Matrix I I ℝ) (h : P*X*Pᵀ=P*Y*Pᵀ) : X=Y := by
      have right : Pᵀ*(P⁻¹)ᵀ=1 := by rw [←transpose_mul,li,transpose_one]
      have e := congrArg (fun M : Matrix I I ℝ ↦ P⁻¹*M*(P⁻¹)ᵀ) h
      simp only [←mul_assoc,li,one_mul] at e; simpa only [mul_assoc,right,mul_one] using e
    have one := congrArg Prod.fst obs; have two := congrArg Prod.snd obs
    change P*Pᵀ=Q*Qᵀ at one; change P*diagonal d*Pᵀ=Q*diagonal D*Qᵀ at two
    rw [←fac,transpose_mul] at one two
    have orth : U*Uᵀ=1 := cancel _ _ (by simpa only [mul_assoc,mul_one,one_mul] using one.symm)
    have other := mul_eq_one_comm.mp orth
    have rev : Q*Uᵀ=P := by rw [←fac,mul_assoc,orth,mul_one]
    have tag : U*diagonal D*Uᵀ=diagonal d := cancel _ _ (by simpa only [mul_assoc] using two.symm)
    have comm : U*diagonal D=diagonal d*U := by
      have e := congrArg (fun M : Matrix I I ℝ ↦ M*U) tag
      simpa only [mul_assoc,other,mul_one] using e
    have vec : U *ᵥ 1=1 := by
      have e : P *ᵥ (U *ᵥ 1)=P *ᵥ 1 := by rw [mulVec_mulVec,fac,pr,qr]
      apply_fun (fun v ↦ P⁻¹ *ᵥ v) at e
      simpa only [mulVec_mulVec,←mul_assoc,li,one_mul,one_mulVec] using e
    have col : Uᵀ *ᵥ 1=1 := by conv_lhs => rw [←vec,mulVec_mulVec,other,one_mulVec]
    have row i : (∑ j,U i j)=1 := by simpa [mulVec,dotProduct] using congrFun vec i
    have unit j : (∑ i,U i j)=1 := by simpa [mulVec,dotProduct] using congrFun col j
    have label i j : U i j*D j=d i*U i j := by
      have e := congrArg (fun M : Matrix I I ℝ ↦ M i j) comm
      simpa only [mul_diagonal,diagonal_mul] using e
    have scale i : G*P o i+F=g*P o i+f := by
      have mix := congrArg (fun M : Matrix I I ℝ ↦ M o i) rev
      change (∑ j,Q o j*U i j)=P o i at mix
      have e := sum_congr (s₁:=univ) rfl (fun j _ ↦ label i j)
      have ex j : U i j*D j=G*(Q o j*U i j)+F*U i j := by dsimp only [D]; ring
      simp_rw [ex] at e
      rwa [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,mix,row,mul_one,mul_one] at e
    have gain : G=g := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr sep); linear_combination scale a-scale b
    have floor : F=f := by have e := scale a; rw [gain] at e; linarith only [e]
    refine ⟨gain.symm,floor.symm,?_⟩; intro size
    have support i j (nz : U i j≠0) : P o i=Q o j := by
      have e := label i j; dsimp only [D,d] at e; rw [gain,floor] at e
      apply mul_right_cancel₀ (mul_ne_zero pg.ne' nz); linear_combination -e
    have basis j : ∃ k,U k j=1 ∧ ∀ i,i≠k → U i j=0 := by
      obtain ⟨k,live⟩ : ∃ k,U k j≠0 := by by_contra! all; have e := unit j; simp [all] at e
      have off i (ik : i≠k) : U i j=0 := by
        by_contra nz
        have rest s (sk : s≠k) (si : s≠i) : U s j=0 := by
          by_contra z; have v := size k i s ((support k j live).trans (support i j nz).symm)
            ((support k j live).trans (support s j z).symm); grind
        have short (v : I → ℝ) (h : ∀ s,s≠k → s≠i → v s=0) : (∑ s,v s)=v i+v k := by
          rw [←sum_subset (s₁:=({i,k}:Finset I)) (subset_univ _)
            (fun s _ out ↦ h s (by grind) (by grind))]
          simp [ik]
        have sum1 := unit j; rw [short _ rest] at sum1
        have norm := congrArg (fun M : Matrix I I ℝ ↦ M j j) other
        change (∑ s,U s j*U s j)=(1 : Matrix I I ℝ) j j at norm
        rw [short _ (fun s sk si ↦ by rw [rest _ sk si,zero_mul]),one_apply_eq] at norm
        have prod : U i j*U k j=0 := by nlinarith only [sum1,norm,congrArg (fun t : ℝ ↦ t^2) sum1]
        exact (mul_ne_zero nz live) prod
      have sum1 := unit j; rw [sum_eq_single_of_mem k (mem_univ _) (fun i _ ne ↦ off i ne)] at sum1
      exact ⟨k,sum1,off⟩
    choose k head tail using basis
    have each i j : U i j=if i=k j then 1 else 0 := by by_cases h : i=k j <;> simp [h,head,tail]
    have inj : Function.Injective k := by
      intro i j eq; by_contra ne; have e := congrArg (fun M : Matrix I I ℝ ↦ M i j) other
      change (∑ t,U t i*U t j)=(1 : Matrix I I ℝ) i j at e
      simp [each,eq,ne] at e
    refine ⟨Equiv.ofBijective k ⟨inj,Finite.surjective_of_injective inj⟩,?_⟩; intro i j
    change Q i j=P i (k j); rw [←fac,Matrix.mul_apply]; simp [each,mul_ite]
  · rintro rfl rfl ⟨σ,eq⟩; apply Prod.ext <;> ext i j
    · change (P*Pᵀ) i j=(Q*Qᵀ) i j
      simpa only [Matrix.mul_apply,transpose_apply,eq] using (σ.sum_comp (fun k ↦ P i k*P j k)).symm
    · change (P*diagonal (fun j ↦ g*P o j+f)*Pᵀ) i j=(Q*diagonal (fun j ↦ g*Q o j+f)*Qᵀ) i j
      rw [Matrix.mul_apply,Matrix.mul_apply]; simpa only [mul_diagonal,transpose_apply,eq] using
        (σ.sum_comp (fun k ↦ P i k*(g*P o k+f)*P j k)).symm

end MathlibExt.Probability.PrivateAnchorTripleCollisionSpectra
