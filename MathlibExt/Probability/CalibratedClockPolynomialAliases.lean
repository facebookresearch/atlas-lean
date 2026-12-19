/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identifiability of a finite random walk clock

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, pp. 35–37; §4.3.2.1, graph squaring, pp. 105–106. Vadhan
describes walk transitions and powers. The unobserved finite clock and sharp probability-law alias
criterion are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CalibratedClockPolynomialAliases
open Finset Polynomial Matrix

/-- **Finite clock law.** Its coefficient at $k$ is the probability of taking $k$
steps. Nonnegative coefficients and value one at one express probability normalization.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, pp. 35–37; §4.3.2.1, graph squaring, pp. 105–106. Vadhan
considers powers of transition matrices. This finite independent clock is defined here. -/
def Law (p : ℝ[X]) := (∀ k,0 ≤ p.coeff k) ∧ p.eval 1=1

/-- **First possible horizon for two indistinguishable clock laws.** Observe the
mixture of powers of a known finite real matrix. Use the least common multiple of its minimal
polynomial and $X-1$, recording both the matrix observation and normalization. Two clock laws
give the same table exactly when their difference is divisible by this polynomial. Its degree
is the smallest support horizon permitting two different normalized nonnegative clocks with
identical observations. For a walk, a horizon of $h$ allows all step counts from zero to $h$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, pp. 35–37; §4.3.2.1, graph squaring, pp. 105–106. Vadhan
describes walks by transition powers. The independent-clock readout and sharp alias degree for
genuine probability laws are proved here. -/
theorem horizon {I : Type*} [Fintype I] [DecidableEq I] (T : Matrix I I ℝ) :
    let M := GCDMonoid.lcm (minpoly ℝ T) (X-C (1:ℝ)); let H := M.natDegree
    (∀ p q : ℝ[X],Law p → Law q → ((aeval T) p=(aeval T) q ↔ M ∣ p-q)) ∧
      IsLeast {k : ℕ | ∃ p q : ℝ[X],Law p ∧ Law q ∧ p≠q ∧ p.natDegree ≤ k ∧ q.natDegree ≤ k ∧
        (aeval T) p=(aeval T) q} H := by
  classical
  intro M H
  have minN := (minpoly.monic T.isIntegral).ne_zero
  have nz : M≠0 := by
    intro z
    have div : M ∣ (minpoly ℝ T)*(X-C (1:ℝ)) := lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..)
    rw [z,zero_dvd_iff] at div; exact (mul_ne_zero minN (X_sub_C_ne_zero 1)) div
  have mz : (aeval T) M=0 := minpoly.dvd_iff.mp (dvd_lcm_left ..)
  have root : M.eval 1=0 := (dvd_iff_isRoot.mp (dvd_lcm_right ..) : IsRoot M 1)
  have eq (p q : ℝ[X]) (pl : Law p) (ql : Law q) : (aeval T) p=(aeval T) q ↔ M ∣ p-q := by
    have normal : X-C (1:ℝ) ∣ p-q := dvd_iff_isRoot.mpr (by simp [IsRoot,pl.2,ql.2])
    dsimp only [M]; rw [_root_.lcm_dvd_iff,minpoly.dvd_iff,map_sub,sub_eq_zero]; tauto
  let F : ℝ[X] := ∑ i ∈ range (H+1),monomial i (|M.coeff i|+1)
  have cf k : F.coeff k=if k ≤ H then |M.coeff k|+1 else 0 := by
    dsimp only [F]; rw [finsetSum_coeff]
    simp only [coeff_monomial,Finsupp.single_apply,sum_ite_eq',mem_range,Nat.lt_succ_iff]
  have cm k (out : H < k) : M.coeff k=0 := coeff_eq_zero_of_natDegree_lt out
  have fdeg : F.natDegree ≤ H :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun k h ↦ by simp [cf,h.not_ge])
  let Z := F.eval 1; have pos : 0 < Z := by
    dsimp only [Z,F]; simp only [eval_finsetSum,eval_monomial,one_pow,mul_one]; apply sum_pos
    · intro i _; linarith only [abs_nonneg (M.coeff i)]
    · exact ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  let p := C Z⁻¹*F; let q := C Z⁻¹*(F+M)
  have pl : Law p := by
    refine ⟨?_,?_⟩
    · intro k; dsimp only [p]; rw [coeff_C_mul,cf]; split_ifs <;> positivity
    · change (C Z⁻¹*F).eval 1=1; rw [eval_mul,eval_C]; exact inv_mul_cancel₀ pos.ne'
  have ql : Law q := by
    refine ⟨?_,?_⟩
    · intro k; dsimp only [q]; rw [coeff_C_mul,coeff_add,cf]
      apply mul_nonneg (inv_nonneg.mpr pos.le)
      split_ifs with low
      · linarith only [neg_abs_le (M.coeff k)]
      · simp [cm k (lt_of_not_ge low)]
    · dsimp only [q]; rw [eval_mul,eval_add,eval_C,root,add_zero]; exact inv_mul_cancel₀ pos.ne'
  refine ⟨eq,⟨⟨p,q,pl,ql,?_,?_,?_,?_⟩,?_⟩⟩
  · intro same; have e := mul_left_cancel₀ (C_ne_zero.mpr (inv_ne_zero pos.ne')) same
    exact nz (by change F=F+M at e; linear_combination -e)
  · dsimp [p]; rwa [natDegree_C_mul (inv_ne_zero pos.ne')]
  · dsimp only [q]; rw [natDegree_C_mul (inv_ne_zero pos.ne')]
    exact (natDegree_add_le F M).trans (max_le fdeg le_rfl)
  · dsimp only [p,q]; rw [map_mul,map_mul,map_add,mz,add_zero]
  · rintro k ⟨p,q,pl,ql,ne,pd,qd,hit⟩; exact (natDegree_le_of_dvd ((eq _ _ pl ql).mp hit)
      (sub_ne_zero.mpr ne)).trans ((natDegree_sub_le p q).trans (max_le pd qd))

end MathlibExt.Probability.CalibratedClockPolynomialAliases
