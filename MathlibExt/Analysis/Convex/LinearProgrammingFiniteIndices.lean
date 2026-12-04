/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearProgrammingDuality

/-!
# Linear programming duality over finite index types

`MathlibExt.Analysis.Convex.LPDuality.strong_linear_programming_duality` and the weak duality
theorem are stated for matrices indexed by `Fin m` and `Fin n`. This file states both for an
arbitrary finite row type `R` and column type `C`, as needed for LPs whose constraints and
variables are indexed by structured finite types such as sums and products. The strong form
is obtained from the `Fin` version by reindexing along `Fintype.equivFin`.

Informal source: George B. Dantzig, *Linear Programming and Extensions*,
Princeton University Press, 1963, strong duality theorem.
-/

@[expose] public section

open Matrix

namespace MathlibExt.Analysis.Convex.LPDuality

/-- **Weak LP duality over finite index types.** For a real matrix `A` with finite row type `R`
and column type `C`, every `x ≥ 0` with `A *ᵥ x ≤ b` and every `y ≥ 0` with `c ≤ Aᵀ *ᵥ y`
satisfy `c ⬝ᵥ x ≤ b ⬝ᵥ y`. -/
theorem weak_linear_programming_duality_of_fintype {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℝ) (b : R → ℝ) (c : C → ℝ)
    {x : C → ℝ} (hx : ∀ k, 0 ≤ x k) (hAx : ∀ r, (A *ᵥ x) r ≤ b r)
    {y : R → ℝ} (hy : ∀ r, 0 ≤ y r) (hAty : ∀ k, c k ≤ (Aᵀ *ᵥ y) k) :
    c ⬝ᵥ x ≤ b ⬝ᵥ y := by
  calc c ⬝ᵥ x ≤ (Aᵀ *ᵥ y) ⬝ᵥ x :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hAty k) (hx k)
    _ = x ⬝ᵥ (Aᵀ *ᵥ y) := dotProduct_comm _ _
    _ = y ⬝ᵥ (A *ᵥ x) := Matrix.dotProduct_transpose_mulVec A x y
    _ ≤ y ⬝ᵥ b := Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hAx r) (hy r)
    _ = b ⬝ᵥ y := dotProduct_comm _ _

/-- **Strong LP duality over finite index types.** This is
`strong_linear_programming_duality` reindexed from `Fin m` and `Fin n` to arbitrary finite row
and column types `R` and `C`: if `max { c ⬝ᵥ x | x ≥ 0, A *ᵥ x ≤ b }` is feasible and bounded
above, then some primal feasible `x` and some dual feasible `y` (`y ≥ 0`, `c ≤ Aᵀ *ᵥ y`) have
`c ⬝ᵥ x = b ⬝ᵥ y`. -/
theorem strong_linear_programming_duality_of_fintype {R C : Type*} [Fintype R] [Fintype C]
    (A : Matrix R C ℝ) (b : R → ℝ) (c : C → ℝ)
    (hfeas : ∃ x : C → ℝ, (∀ k, 0 ≤ x k) ∧ ∀ r, (A *ᵥ x) r ≤ b r)
    (hbdd : ∃ B : ℝ, ∀ x : C → ℝ, (∀ k, 0 ≤ x k) → (∀ r, (A *ᵥ x) r ≤ b r) → c ⬝ᵥ x ≤ B) :
    ∃ x : C → ℝ, ∃ y : R → ℝ,
      (∀ k, 0 ≤ x k) ∧ (∀ r, (A *ᵥ x) r ≤ b r) ∧
      (∀ r, 0 ≤ y r) ∧ (∀ k, c k ≤ (Aᵀ *ᵥ y) k) ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  set eR := Fintype.equivFin R
  set eC := Fintype.equivFin C
  set A' : Matrix (Fin (Fintype.card R)) (Fin (Fintype.card C)) ℝ := A.submatrix eR.symm eC.symm
  -- Transport of products and objectives along the reindexing.
  have hmul : ∀ x' : Fin (Fintype.card C) → ℝ, ∀ r,
      (A' *ᵥ x') (eR r) = (A *ᵥ (x' ∘ eC)) r := by
    intro x' r
    simp [A', submatrix_mulVec_equiv]
  have hmul' : ∀ x' : Fin (Fintype.card C) → ℝ, ∀ r',
      (A' *ᵥ x') r' = (A *ᵥ (x' ∘ eC)) (eR.symm r') := by
    intro x' r'
    simpa using hmul x' (eR.symm r')
  have htmul : ∀ y' : Fin (Fintype.card R) → ℝ, ∀ k',
      (A'ᵀ *ᵥ y') k' = (Aᵀ *ᵥ (y' ∘ eR)) (eC.symm k') := by
    intro y' k'
    simp [A', transpose_submatrix, submatrix_mulVec_equiv]
  have hdot : ∀ (u : C → ℝ) (x' : Fin (Fintype.card C) → ℝ),
      (u ∘ eC.symm) ⬝ᵥ x' = u ⬝ᵥ (x' ∘ eC) := fun u x' => comp_equiv_symm_dotProduct u x' eC
  have hdotR : ∀ (u : R → ℝ) (y' : Fin (Fintype.card R) → ℝ),
      (u ∘ eR.symm) ⬝ᵥ y' = u ⬝ᵥ (y' ∘ eR) := fun u y' => comp_equiv_symm_dotProduct u y' eR
  have hfeas' : ∃ x' : Fin (Fintype.card C) → ℝ, (∀ k, 0 ≤ x' k) ∧
      ∀ r, (A' *ᵥ x') r ≤ (b ∘ eR.symm) r := by
    obtain ⟨x, hx, hAx⟩ := hfeas
    refine ⟨x ∘ eC.symm, fun k => hx _, fun r' => ?_⟩
    rw [hmul']
    simpa [Function.comp_def] using hAx (eR.symm r')
  have hbdd' : ∃ B : ℝ, ∀ x' : Fin (Fintype.card C) → ℝ, (∀ k, 0 ≤ x' k) →
      (∀ r, (A' *ᵥ x') r ≤ (b ∘ eR.symm) r) → (c ∘ eC.symm) ⬝ᵥ x' ≤ B := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B, fun x' hx' hAx' => ?_⟩
    rw [hdot]
    refine hB _ (fun k => hx' _) fun r => ?_
    simpa [hmul] using hAx' (eR r)
  obtain ⟨x', y', hx', hAx', hy', hAty', hobj⟩ :=
    strong_linear_programming_duality A' (b ∘ eR.symm) (c ∘ eC.symm) hfeas' hbdd'
  refine ⟨x' ∘ eC, y' ∘ eR, fun k => hx' _, fun r => ?_, fun r => hy' _, fun k => ?_, ?_⟩
  · simpa [hmul] using hAx' (eR r)
  · simpa [htmul] using hAty' (eC k)
  · rw [← hdot, hobj, hdotR]

end MathlibExt.Analysis.Convex.LPDuality
