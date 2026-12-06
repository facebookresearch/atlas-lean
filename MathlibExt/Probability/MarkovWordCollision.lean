/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Collision bounds for finite Markov words

The entrywise square of a common transition matrix governs the probability
that two independent chains continue to match. This file records the uniform
power estimate used in Arratia and Waterman, *An Erdős–Rényi law with shifts*
(1985), Theorem 3, equation (9).
-/

public section

namespace MathlibExt.Probability.MarkovWordCollision

open scoped Matrix

/-- Let $P$ be row-stochastic on a nonempty finite state space and let $Q$ have
    entries $Q_{ij}=P_{ij}^2$. Suppose $Qv=rv$ for $r>0$ and a vector $v$ with
    every coordinate strictly positive. There are constants $c,C>0$ such that
    $c r^n\le (Q^n\mathbf{1})_i\le C r^n$ for every natural exponent $n$ and
    every state $i$, where $\mathbf{1}$ is the all-ones vector. -/
public theorem squaredTransition_pow_mulVec_one_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (hP : P ∈ Matrix.rowStochastic ℝ ι)
    (r : ℝ) (hr : 0 < r) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (heig : Matrix.of (fun i j => (P i j) ^ 2) *ᵥ v = r • v) :
    let Q : Matrix ι ι ℝ := Matrix.of (fun i j => (P i j) ^ 2)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (i : ι),
      c * r ^ n ≤ ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ∧
        ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ≤ C * r ^ n
    := by
  classical
  let Q : Matrix ι ι ℝ := Matrix.of (fun i j => (P i j) ^ 2)
  change ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (i : ι),
    c * r ^ n ≤ ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ∧
      ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ≤ C * r ^ n
  let m := Finset.univ.inf' Finset.univ_nonempty v
  let M := Finset.univ.sup' Finset.univ_nonempty v
  have hm : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hv i)
  have hmin (i : ι) : m ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
  have hmax (i : ι) : v i ≤ M := Finset.le_sup' v (Finset.mem_univ i)
  have hM : 0 < M := (hv (Classical.arbitrary ι)).trans_le (hmax _)
  have hnonneg (n : ℕ) (i j : ι) : 0 ≤ (Q ^ n) i j :=
    Matrix.pow_apply_nonneg
      (fun i j => pow_nonneg ((Matrix.mem_rowStochastic_iff_sum.mp hP).1 i j) 2) n i j
  have hpow (n : ℕ) : (Q ^ n) *ᵥ v = r ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih,
        smul_smul, pow_succ, mul_comm r]
  have hl : M⁻¹ • v ≤ fun _ => (1 : ℝ) := by
    intro i
    change M⁻¹ * v i ≤ 1
    calc
      M⁻¹ * v i ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hmax i) (inv_nonneg.mpr hM.le)
      _ = 1 := inv_mul_cancel₀ hM.ne'
  have hu : (fun _ => (1 : ℝ)) ≤ m⁻¹ • v := by
    intro i
    change 1 ≤ m⁻¹ * v i
    calc
      1 = m⁻¹ * m := (inv_mul_cancel₀ hm.ne').symm
      _ ≤ m⁻¹ * v i := mul_le_mul_of_nonneg_left (hmin i) (inv_nonneg.mpr hm.le)
  refine ⟨M⁻¹ * m, m⁻¹ * M, mul_pos (inv_pos.mpr hM) hm,
    mul_pos (inv_pos.mpr hm) hM, ?_⟩
  intro n i
  have hlo := dotProduct_le_dotProduct_of_nonneg_left hl (hnonneg n i)
  have hup := dotProduct_le_dotProduct_of_nonneg_left hu (hnonneg n i)
  change ((Q ^ n) *ᵥ (M⁻¹ • v)) i ≤ ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i at hlo
  change ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ≤ ((Q ^ n) *ᵥ (m⁻¹ • v)) i at hup
  rw [Matrix.mulVec_smul, hpow] at hlo hup
  simp only [Pi.smul_apply, smul_eq_mul] at hlo hup
  constructor
  · calc
      (M⁻¹ * m) * r ^ n ≤ (M⁻¹ * v i) * r ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmin i) (inv_nonneg.mpr hM.le)) (pow_nonneg hr.le n)
      _ = M⁻¹ * (r ^ n * v i) := by rw [mul_assoc, mul_comm (v i)]
      _ ≤ ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i := hlo
  · calc
      ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ≤ m⁻¹ * (r ^ n * v i) := hup
      _ = (m⁻¹ * v i) * r ^ n := by rw [mul_comm (r ^ n), ← mul_assoc]
      _ ≤ (m⁻¹ * M) * r ^ n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmax i) (inv_nonneg.mpr hm.le)) (pow_nonneg hr.le n)

end MathlibExt.Probability.MarkovWordCollision
