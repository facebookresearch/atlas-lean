/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Pooled return audit for order effects of two long update blocks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan studies walks via transition powers. The
odd-block return comparison detecting commutation of two update rules is local.
-/

@[expose] public section

namespace MathlibExt.Probability.OddBlockReturnOrderAudit
open Matrix Finset

private theorem unpower {I : Type*} [Fintype I] [DecidableEq I] {A C : Matrix I I ℝ}
    (h : A.IsHermitian) {k : ℕ} (odd : Odd k) (eq : A ^ k * C = C * A ^ k) : A * C = C * A := by
  classical
  let F := Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) h.eigenvectorUnitary
  let d := h.eigenvalues; let T := F.symm C
  have spec : A=F (diagonal d) := by simpa [F,d,Function.comp_def] using h.spectral_theorem
  have changed := congrArg F.symm eq
  rw [spec,←map_pow] at changed
  simp only [map_mul,StarAlgEquiv.symm_apply_apply,diagonal_pow] at changed
  suffices e : diagonal d*T=T*diagonal d by rw [spec,←show F T=C from F.apply_symm_apply
      C,←map_mul,←map_mul,e]
  ext i j; have v := congrArg (fun M : Matrix I I ℝ ↦ M i j) changed
  change (diagonal (d^k)*T) i j=(T*diagonal (d^k)) i j at v
  rw [diagonal_mul,mul_diagonal,Pi.pow_apply,Pi.pow_apply] at v; rw [diagonal_mul,mul_diagonal]
  by_cases z : T i j=0
  · simp [z]
  · have m : d i^k=d j^k := mul_right_cancel₀ z (by linarith only [v])
    rw [odd.strictMono_pow.injective m,mul_comm]

private theorem gram {I : Type*} [Fintype I] (M : Matrix I I ℝ) : (Mᴴ*M).trace=0 ↔ M=0 := by
  change (∑ i, ∑ j, Mᴴ i j*M j i)=0 ↔ M=0
  simp only [conjTranspose_apply,star_trivial]
  constructor
  · intro h
    have col := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sum_nonneg (fun j _ ↦ mul_self_nonneg (M
        j i)))).1 h
    ext i j
    have v := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (M i j))).1 (col j
        (mem_univ _)) i (mem_univ _)
    simpa using (mul_self_eq_zero.mp v)
  · rintro rfl; simp

/-- **Two pooled return readings at long odd block sizes detect all one-step order effects.**
Let two symmetric finite-state transition tables run in blocks of odd lengths $2m+3$
and $2n+3$. Compare four-block schedules: first two blocks of each type together, then
two alternating pairs. Only total diagonal mass is read, not the endpoint table or the
starting site; dividing by the state count gives the uniform-start return chance. The
readings coincide exactly when the underlying one-step matrices commute. No spectral
positivity or invertibility is assumed, so a block may retain negative or zero modes.
The matrix identity also holds for real symmetric weights not normalized as probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan describes random walks using transition
powers. Detecting one-step schedule dependence from two pooled long-block return readings is
local. -/
theorem audit {I : Type*} [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ)
    (ha : A.IsHermitian) (hb : B.IsHermitian) (m n : ℕ) :
    let k := 2*m+3; let l := 2*n+3; let C := A^k; let D := B^l
    (C*C*(D*D)).trace=(C*D*(C*D)).trace ↔ A*B=B*A := by
  intro k l C D
  have hc : Cᴴ=C := (ha.pow k).eq; have hd : Dᴴ=D := (hb.pow l).eq
  have first : (D*C*(C*D)).trace=(C*C*(D*D)).trace := by
    rw [show D*C*(C*D)=D*(C*C*D) by noncomm_ring,trace_mul_comm D _]; simp only [mul_assoc]
  have other : (C*D*(D*C)).trace=(C*C*(D*D)).trace := by
    rw [←mul_assoc,trace_mul_cycle]; simp only [mul_assoc]
  have alt : (D*C*(D*C)).trace=(C*D*(C*D)).trace := by
    rw [←mul_assoc,trace_mul_cycle]; simp only [mul_assoc]
  let E := C*D-D*C
  have difference : (Eᴴ*E).trace=2*((C*C*(D*D)).trace-(C*D*(C*D)).trace) := by
    dsimp [E]
    rw [conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hc,hd,sub_mul,mul_sub,mul_sub]
    simp only [trace_sub,first,other,alt]; ring
  constructor
  · intro eq
    rw [eq,sub_self,mul_zero] at difference
    have cd := sub_eq_zero.mp ((gram E).1 difference)
    have one := unpower ha (show Odd k from ⟨m+1,by dsimp [k]; omega⟩) cd
    exact (unpower hb (show Odd l from ⟨n+1,by dsimp [l]; omega⟩) one.symm).symm
  · intro h; have cd : C*D=D*C := (Commute.pow_pow (show Commute A B from h) k l).eq
    have e : E=0 := sub_eq_zero.mpr cd
    rw [e] at difference
    simp only [conjTranspose_zero,zero_mul,trace_zero] at difference
    linarith only [difference]

end MathlibExt.Probability.OddBlockReturnOrderAudit
