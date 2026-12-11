/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype

/-!
# Equality in the signed-sum bound

Among signed sums of $m$ vectors in the unit ball there is one of norm at most $\sqrt m$.
The minimum attains that bound precisely when the vectors are unit vectors and the real part of
their Gram matrix is the identity.

## Main results

* `InnerProductSpace.min_signedSum_norm_le_and_eq_iff`: the bound and its equality cases.
-/

public section

open Finset MathlibExt.Analysis.InnerProductSpace.RademacherTypeCotype

namespace InnerProductSpace

variable {K E : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E] {m : ℕ}

private theorem orthogonal_of_constant (v : Fin m → E) {c : ℝ}
    (h : ∀ ε : Fin m → Bool, ‖∑ i, rademacherSign K ε i • v i‖ ^ 2 = c) :
    Pairwise fun i j ↦ RCLike.re (inner K (v i) (v j)) = 0 := by
  intro i j hij
  let t := (univ.erase i).erase j
  let w := ∑ k ∈ t, v k
  let ε (a b : Bool) (k : Fin m) := if k = i then a else if k = j then b else true
  have hf (a b : Bool) :
      ‖w + (if b then v j else -v j) + (if a then v i else -v i)‖ ^ 2 = c := by
    have hs := h (ε a b)
    have hj : j ∈ univ.erase i := by simp [hij.symm]
    rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hj] at hs
    have ht : ∑ k ∈ t, rademacherSign K (ε a b) k • v k = w := by
      apply sum_congr rfl
      intro k hk
      have hkj := (mem_erase.mp hk).1
      have hki := (mem_erase.mp (mem_erase.mp hk).2).1
      simp [rademacherSign, ε, hki, hkj]
    change ‖(∑ k ∈ t, _) + _ + _‖ ^ 2 = c at hs
    rw [ht] at hs
    cases a <;> cases b <;> simpa [ε, rademacherSign, hij.symm] using hs
  have h₁ := hf true true
  have h₂ := hf true false
  have h₃ := hf false true
  have h₄ := hf false false
  simp only [ite_true, Bool.false_eq_true, ite_false, norm_add_sq (𝕜 := K), inner_add_left,
    inner_neg_left, inner_neg_right, map_add, map_neg, norm_neg] at h₁ h₂ h₃ h₄
  rw [inner_re_symm (𝕜 := K) (v i) (v j)]
  linarith

private theorem signed_sq_of_orthogonal (v : Fin m → E) (hu : ∀ i, ‖v i‖ = 1)
    (ho : Pairwise fun i j ↦ RCLike.re (inner K (v i) (v j)) = 0) (ε : Fin m → Bool) :
    ‖∑ i, rademacherSign K ε i • v i‖ ^ 2 = m := by
  let w (i : Fin m) := rademacherSign K ε i • v i
  have hdiag (i : Fin m) : RCLike.re (inner K (w i) (w i)) = 1 := by
    rw [inner_self_eq_norm_sq]
    simp [w, norm_smul, norm_rademacherSign, hu]
  have hoff {i j : Fin m} (hij : i ≠ j) : RCLike.re (inner K (w i) (w j)) = 0 := by
    cases hi : ε i <;> cases hj : ε j <;> simp [w, rademacherSign, hi, hj, ho hij]
  change ‖∑ i, w i‖ ^ 2 = _
  rw [← inner_self_eq_norm_sq (𝕜 := K), sum_inner]
  simp only [inner_sum, map_sum]
  have hrow (i : Fin m) : ∑ j, RCLike.re (inner K (w i) (w j)) = 1 := by
    rw [sum_eq_single i (fun j _ hji ↦ hoff hji.symm) (by simp), hdiag]
  simp [hrow]

/-- **The sharp signed-sum bound and its equality cases.** For $m$ vectors of norm at most one,
the minimum norm of their signed sums is at most $\sqrt m$. It equals $\sqrt m$ if and only if
every vector has norm one and the real part of the inner product of any two distinct members is
zero. The signs are real signs $+1$ and $-1$, also when the vectors are complex.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024,
[§6A, Exercise 23, p. 193](https://linear.axler.net/LADR4e.pdf#page=207), for the upper bound.
The characterization of equality is derived here. -/
theorem min_signedSum_norm_le_and_eq_iff (v : Fin m → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    let d := ⨅ ε : Fin m → Bool, ‖∑ i, rademacherSign K ε i • v i‖
    d ≤ Real.sqrt m ∧ (d = Real.sqrt m ↔
      (∀ i, ‖v i‖ = 1) ∧ Pairwise fun i j ↦ RCLike.re (inner K (v i) (v j)) = 0) := by
  let f (ε : Fin m → Bool) := ‖∑ i, rademacherSign K ε i • v i‖
  have hsq (i : Fin m) : ‖v i‖ ^ 2 ≤ 1 := by nlinarith [hv i, norm_nonneg (v i)]
  have htotal : ∑ i, ‖v i‖ ^ 2 ≤ m := by
    simpa using sum_le_sum (s := univ) (fun i _ ↦ hsq i)
  have hbound : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ε, rfl⟩
    exact norm_nonneg _
  have hbudget : ∑ ε, f ε ^ 2 ≤ ∑ _ : Fin m → Bool, (m : ℝ) := by
    rw [sum_rademacher_sq_norm_eq, sum_const, card_univ, card_sign_vectors, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left htotal (by positivity)
  have hsqrt := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  change iInf f ≤ _ ∧ (iInf f = _ ↔ _)
  constructor
  · obtain ⟨ε, _, hε⟩ := exists_le_of_sum_le univ_nonempty hbudget
    exact (ciInf_le hbound ε).trans (by nlinarith [Real.sqrt_nonneg (m : ℝ)])
  constructor
  · intro heq
    have hmin (ε) : (m : ℝ) ≤ f ε ^ 2 := by
      have hle := ciInf_le hbound ε
      rw [heq] at hle
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    have he := hbudget.antisymm (sum_le_sum fun ε _ ↦ hmin ε)
    have hall (ε) := (sum_eq_sum_iff_of_le (fun ε _ ↦ hmin ε)).mp he.symm ε (mem_univ ε)
    have ht : ∑ i, ‖v i‖ ^ 2 = (m : ℝ) := by
      change (∑ ε, ‖∑ i, rademacherSign K ε i • v i‖ ^ 2) = _ at he
      rw [sum_rademacher_sq_norm_eq, sum_const, card_univ, card_sign_vectors, nsmul_eq_mul] at he
      push_cast at he
      exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ m ≠ 0) he
    refine ⟨fun i ↦ ?_, orthogonal_of_constant v (fun ε ↦ (hall ε).symm)⟩
    have hh := (sum_eq_sum_iff_of_le (fun i _ ↦ hsq i)).mp (by simpa using ht) i (mem_univ i)
    nlinarith [norm_nonneg (v i)]
  · rintro ⟨hu, ho⟩
    have h (ε) : f ε = Real.sqrt m := by
      have hs := signed_sq_of_orthogonal v hu ho ε
      change f ε ^ 2 = _ at hs
      have hn : 0 ≤ f ε := norm_nonneg _
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    simp only [show f = fun _ ↦ Real.sqrt m from funext h, ciInf_const]

end InnerProductSpace
