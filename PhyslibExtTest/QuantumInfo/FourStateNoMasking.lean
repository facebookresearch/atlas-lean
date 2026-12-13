/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.FourStateNoMasking
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.RealSqrt

noncomputable section

open QuantumMasking Matrix Complex Finset
open scoped Matrix

namespace MaskingExamples

/-- A qubit with equal probabilities and second amplitude of phase $t$. -/
private def balanced (t : ℂ) (ht : ‖t‖ = 1) : Ket (Fin 2) where
  vec j := ((Real.sqrt 2 : ℂ)⁻¹) * (if j = 0 then 1 else t)
  normalized' := by norm_num [Fin.sum_univ_two, ht, inv_pow, Real.sq_sqrt]

-- Both outputs of copying forget the relative phase, but the joint coherence retains it.
example : let x := balanced I (by simp)
    let ψ := encodedKet (copyingMap (Fin 2)) (copying_isometry _) x
    (MState.pure ψ).traceRight.m 0 0 = 1 / 2 ∧ (MState.pure ψ).traceLeft.m 0 1 = 0 ∧
    (MState.pure ψ).m (0, 0) (1, 1) = -I / 2 := by
  intro x ψ; obtain ⟨hA, hB⟩ := copy_marginals x
  change (MState.pure ψ).traceRight.m = _ at hA; change (MState.pure ψ).traceLeft.m = _ at hB
  rw [hA, hB]
  norm_num [ψ, x, balanced, encodedKet, copyingMap, Matrix.mulVec, dotProduct, Ket.apply,
    MState.pure_apply, Fin.sum_univ_two, Complex.normSq_mul, Complex.normSq_inv,
    Complex.normSq_ofReal, Real.mul_self_sqrt, Complex.star_def]
  rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num; ring

-- The quantification over a set is pairwise, so an empty set and a singleton are both maskable.
example (x : Ket (Fin 2)) : Masks (copyingMap (Fin 2)) (copying_isometry _) ∅ ∧
    Masks (copyingMap (Fin 2)) (copying_isometry _) {x} := by simp [copy_masks_iff]

/-- A different isometry: the two columns are $\Phi^+$ and $i\Phi^-$, respectively. -/
private def twisted : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of fun p k ↦
  if p.1 = p.2 then (Real.sqrt 2 : ℂ)⁻¹ * (if k = 0 then 1 else if p.1 = 0 then I else -I)
  else 0

private lemma twisted_iso : twisted.Isometry := by
  change twistedᴴ * twisted = 1; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [twisted, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt]; ring_nf; norm_num [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt]

-- The first three probes really can be masked together: both marginals are I/2.
private lemma three_masks : Masks twisted twisted_iso
    {Ket.basis 0, Ket.basis 1, balanced 1 (by simp)} := by
  let f := fun x ↦ MState.pure (encodedKet twisted twisted_iso x)
  have sym (x : Ket (Fin 2)) (a b : Fin 2) :
      (twisted *ᵥ x.vec) (a, b) = (twisted *ᵥ x.vec) (b, a) := by
    by_cases h : a = b
    · subst b; rfl
    · simp [Matrix.mulVec, dotProduct, twisted, h, Ne.symm h]
  have same (x : Ket (Fin 2)) : (f x).traceLeft = (f x).traceRight := by
    apply MState.ext_m; ext i j
    change (∑ k : Fin 2, (twisted *ᵥ x.vec) (k, i) * star ((twisted *ᵥ x.vec) (k, j))) =
      ∑ k : Fin 2, (twisted *ᵥ x.vec) (i, k) * star ((twisted *ᵥ x.vec) (j, k))
    apply sum_congr rfl; intro k _
    exact congrArg₂ (fun u v : ℂ ↦ u * star v) (sym x k i) (sym x k j)
  have h4 : Real.sqrt 2 ^ 4 = 4 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have half (x) (hx : x ∈ ({Ket.basis 0, Ket.basis 1, balanced 1 (by simp)} : Set _)) :
      (f x).traceRight.m = (1 / 2 : ℂ) • 1 := by
    ext i j
    change (∑ k : Fin 2, (twisted *ᵥ x.vec) (i, k) * star ((twisted *ᵥ x.vec) (j, k))) = _
    rcases hx with h | h | h <;> change x = _ at h <;> subst x <;> fin_cases i <;> fin_cases j <;>
      norm_num [twisted, Ket.basis, balanced, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.one_apply, Complex.star_def] <;> ring_nf <;>
      norm_num [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt, h4]
  intro x hx y hy
  have h : (f x).traceRight = (f y).traceRight := MState.ext_m ((half x hx).trans (half y hy).symm)
  exact ⟨h, (same x).trans (h.trans (same y).symm)⟩

-- The +i probe breaks the triple's masking: its output has first-qubit population one at 1.
example : let f := fun x ↦ MState.pure (encodedKet twisted twisted_iso x)
    Masks twisted twisted_iso {Ket.basis 0, Ket.basis 1, balanced 1 (by simp)} ∧
    (f (balanced I (by simp))).traceRight.m 1 1 = 1 ∧
    ¬Masks (copyingMap (Fin 2)) (copying_isometry _) {Ket.basis 0, Ket.basis 1} := by
  intro f; refine ⟨three_masks, ?_, ?_⟩
  · have h4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    let x := balanced I (by simp)
    change (∑ k : Fin 2, (twisted *ᵥ x.vec) (1, k) * star ((twisted *ᵥ x.vec) (1, k))) = 1
    norm_num [x, twisted, balanced, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.star_def]
    ring_nf; norm_num [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt, h4]
  · rw [copy_masks_iff]; intro h
    have ne := h (Ket.basis 0) (by simp) (Ket.basis 1) (by simp) 0
    norm_num [Ket.basis, Ket.apply] at ne

end MaskingExamples
