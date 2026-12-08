/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fin.Rev
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-taxon identifiability of strand-symmetric Markov models

In a two-taxon (cherry) discrete Markov model with root distribution `π` and
transition matrices `Pa`, `Pb` to the leaves, the joint leaf distribution
`J = Pbᵀ * diag π * Pa` determines `π`, `Pa` and `Pb` up to one common
permutation of the hidden root states commuting with nucleotide
complementation, provided the transitions are invertible strand-symmetric
stochastic matrices and the root distribution is compositionally asymmetric.

The proof conjugates the observed `J` by the reversal matrix `S`: since the
transitions commute with `S`, `S * J * S = Pbᵀ * diag (π ∘ rev) * Pa`, hence
`J⁻¹ * (S * J * S) = Pa⁻¹ * Λ * Pa` where `Λ` is the diagonal matrix of
complementary-frequency ratios. Compositional asymmetry makes the four ratios
pairwise distinct, so the invertible intertwiner `U = Pa' * Pa⁻¹` is monomial.
The row sums of `Pa` and `Pa'` fix its nonzero entries to `1`, so `U` is a
permutation matrix; commutation with `S` forces the permutation to commute with
complementation, and the diagonal equation `diag π = Vᵀ * diag π' * U` then
determines the root frequencies and the second transition matrix.

## Main results

* `StrandSymmetric`: strand symmetry of a `4 × 4` transition matrix.
* `CompositionallyAsymmetric`: strict positivity with distinct
  complementary-frequency ratios of a root distribution.
* `parameters_identifiable`: the two-taxon identifiability theorem above.

Source: Benjamin D. Kaehler, "Full Reconstruction of Non-Stationary
Strand-Symmetric Models on Rooted Phylogenies", arXiv:1610.05057 (2016),
Section 3, Definitions 3.1–3.2 and Lemma 3.1,
https://doi.org/10.48550/arXiv.1610.05057.
-/

@[expose] public section

namespace WantedExt.Biology.StrandSymmetricIdentifiabilityWanted

/-- In the nucleotide order `0 = A`, `1 = C`, `2 = G`, `3 = T`, simultaneous
complementation of the root and leaf states preserves each transition probability. -/
def StrandSymmetric (P : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∀ i j, P i.rev j.rev = P i j

/-- Strictly positive root frequencies with distinct complementary-frequency ratios.
Normalization is imposed separately. -/
def CompositionallyAsymmetric (π : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 < π i) ∧
    π 0 ≠ π 3 ∧
    π 1 ≠ π 2 ∧
    π 0 / π 3 ≠ π 1 / π 2 ∧
    π 0 / π 3 ≠ π 2 / π 1

/-- The reversal (complementation) matrix: row `i` is the basis vector at `i.rev`. -/
private def S : Matrix (Fin 4) (Fin 4) ℝ :=
  Fin.revPerm.permMatrix ℝ

/-- Entries of the reversal matrix. -/
private theorem S_apply (i j : Fin 4) : S i j = if j = i.rev then 1 else 0 := by
  have h : S i j = (if i.rev = j then (1 : ℝ) else 0) := by
    simp [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Fin.revPerm_apply]
  have hc : (i.rev = j) ↔ (j = i.rev) := eq_comm
  simpa [hc] using h

/-- Left multiplication by `S` reverses row indices. -/
private theorem S_mul (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (S * M) i j = M i.rev j := by
  simp [S, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply,
    Fin.revPerm_apply]

/-- Right multiplication by `S` reverses column indices. -/
private theorem mul_S (M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (M * S) i j = M i j.rev := by
  simp [S, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_apply,
    Fin.revPerm_symm, Fin.revPerm_apply]

/-- The reversal matrix is symmetric. -/
private theorem S_transpose : S.transpose = S := by
  simp [S, Matrix.transpose_permMatrix, Equiv.Perm.inv_def, Fin.revPerm_symm]

/-- Strand-symmetric matrices commute with the reversal matrix. -/
private theorem comm_of_symmetric (P : Matrix (Fin 4) (Fin 4) ℝ)
    (hP : StrandSymmetric P) : S * P = P * S := by
  ext i j
  rw [S_mul, mul_S]
  have h := hP i.rev j
  rw [Fin.rev_rev] at h
  exact h.symm

/-- Transposes of matrices commuting with `S` also commute with `S`. -/
private theorem comm_transpose_of_comm (M : Matrix (Fin 4) (Fin 4) ℝ)
    (h : S * M = M * S) : S * M.transpose = M.transpose * S := by
  have hS : S.transpose = S := S_transpose
  calc S * M.transpose = S.transpose * M.transpose := by rw [hS]
    _ = (M * S).transpose := by rw [Matrix.transpose_mul]
    _ = (S * M).transpose := by rw [h]
    _ = M.transpose * S.transpose := by rw [Matrix.transpose_mul]
    _ = M.transpose * S := by rw [hS]

/-- Conjugating a diagonal matrix by `S` reverses its diagonal. -/
private theorem S_conj_diagonal (d : Fin 4 → ℝ) :
    S * Matrix.diagonal d * S = Matrix.diagonal (fun i => d i.rev) := by
  ext i j
  rw [mul_S, S_mul, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h2 : i.rev ≠ j.rev := fun hcon => h (Fin.rev_injective hcon)
    simp [h, h2]

/-- Inverses of invertible matrices commuting with `S` also commute with `S`. -/
private theorem comm_inv_of_comm (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : IsUnit A.det) (h : S * A = A * S) : S * A⁻¹ = A⁻¹ * S := by
  have key : A⁻¹ * S = S * A⁻¹ := by
    have e1 : A⁻¹ * S * A = S := by
      calc A⁻¹ * S * A = A⁻¹ * (S * A) := by simp only [Matrix.mul_assoc]
        _ = A⁻¹ * (A * S) := by rw [h]
        _ = S := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, one_mul]
    have e2 := congrArg (· * A⁻¹) e1
    rwa [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, mul_one] at e2
  exact key.symm

/-- Conjugating a triple product by `S` when the outer factors commute with `S`. -/
private theorem S_conj_prod (X Y Z : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : S * X = X * S) (hZ : Z * S = S * Z) :
    S * (X * Y * Z) * S = X * (S * Y * S) * Z := by
  have e1 : S * (X * Y) = X * (S * Y) := by
    simp only [← Matrix.mul_assoc]
    rw [hX]
  calc S * (X * Y * Z) * S = (S * (X * Y)) * (Z * S) := by
        simp only [Matrix.mul_assoc]
    _ = (X * (S * Y)) * (S * Z) := by rw [e1, hZ]
    _ = X * (S * Y * S) * Z := by simp only [Matrix.mul_assoc]

/-- A diagonal matrix with positive diagonal is a unit. -/
private theorem isUnit_diagonal_of_pos (d : Fin 4 → ℝ) (h : ∀ i, 0 < d i) :
    IsUnit (Matrix.diagonal d) := by
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (ne_of_gt (h i))

/-- The inverse of an invertible matrix is a unit. -/
private theorem isUnit_inv_of_isUnit_det (A : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : IsUnit A.det) : IsUnit A⁻¹ :=
  IsUnit.of_mul_eq_one A (Matrix.nonsing_inv_mul A hA)

/-- Cancellation of common invertible outer factors. -/
private theorem cancel_middle (L M1 M2 R : Matrix (Fin 4) (Fin 4) ℝ)
    (hL : IsUnit L.det) (hR : IsUnit R.det)
    (h : L * M1 * R = L * M2 * R) : M1 = M2 := by
  have h2 := congrArg (fun Z => L⁻¹ * Z * R⁻¹) h
  have e : ∀ M : Matrix (Fin 4) (Fin 4) ℝ, L⁻¹ * (L * M * R) * R⁻¹ = M := by
    intro M
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv R hR, mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul L hL, one_mul]
  rw [e, e] at h2
  exact h2

/-- Equal conjugates give an intertwining relation for the change of basis. -/
private theorem intertwine_of_conj (X X' L L' : Matrix (Fin 4) (Fin 4) ℝ)
    (hX : IsUnit X.det) (hX' : IsUnit X'.det)
    (h : X⁻¹ * L * X = X'⁻¹ * L' * X') :
    (X' * X⁻¹) * L = L' * (X' * X⁻¹) := by
  have h2 := congrArg (fun Z => X' * Z * X⁻¹) h
  have e1 : X' * (X⁻¹ * L * X) * X⁻¹ = (X' * X⁻¹) * L := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv X hX, mul_one]
  have e2 : X' * (X'⁻¹ * L' * X') * X⁻¹ = L' * (X' * X⁻¹) := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left X' _ hX']
  rw [e1, e2] at h2
  exact h2

/-- Conjugating the joint distribution by `S` diagonalizes to the ratio matrix. -/
private theorem key_conj (X Y : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ)
    (hX : IsUnit X.det) (hY : IsUnit Y.det) (hd : ∀ i, 0 < d i)
    (hXc : X * S = S * X) (hYc : S * Y.transpose = Y.transpose * S) :
    (Y.transpose * Matrix.diagonal d * X)⁻¹
        * (S * (Y.transpose * Matrix.diagonal d * X) * S)
      = X⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹ * d i.rev) * X := by
  have hSJS : S * (Y.transpose * Matrix.diagonal d * X) * S
      = Y.transpose * Matrix.diagonal (fun i => d i.rev) * X := by
    have h := S_conj_prod Y.transpose (Matrix.diagonal d) X hYc hXc
    rwa [S_conj_diagonal] at h
  have hpt : ∀ i : Fin 4, d i * ((d i)⁻¹ * d i.rev) = d i.rev := by
    intro i
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (hd i)), one_mul]
  have hDΛ : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹ * d i.rev)
      = Matrix.diagonal (fun i => d i.rev) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_eq_diagonal_iff]
    exact hpt
  have hYTu : IsUnit Y.transpose :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rwa [Matrix.det_transpose])
  have hJ : IsUnit (Y.transpose * Matrix.diagonal d * X) :=
    IsUnit.mul (IsUnit.mul hYTu (isUnit_diagonal_of_pos d hd))
      ((Matrix.isUnit_iff_isUnit_det X).mpr hX)
  have hJdet : IsUnit (Y.transpose * Matrix.diagonal d * X).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hJX : (Y.transpose * Matrix.diagonal d * X)
        * (X⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹ * d i.rev) * X)
      = S * (Y.transpose * Matrix.diagonal d * X) * S := by
    have e : (Y.transpose * Matrix.diagonal d * X)
          * (X⁻¹ * Matrix.diagonal (fun i => (d i)⁻¹ * d i.rev) * X)
        = Y.transpose
          * (Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹ * d i.rev)) * X := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X X⁻¹ _, Matrix.mul_nonsing_inv X hX, one_mul]
    rw [e, hDΛ, hSJS]
  rw [← hJX]
  exact Matrix.nonsing_inv_mul_cancel_left _ _ hJdet

/-- Distinct positive values give distinct reciprocal ratios. -/
private theorem div_ne_div_of_ne (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : a ≠ b) : b / a ≠ a / b := by
  intro hcon
  rw [div_eq_div_iff (ne_of_gt ha) (ne_of_gt hb)] at hcon
  have hsum : b + a ≠ 0 := ne_of_gt (add_pos hb ha)
  have hfac : (b - a) * (b + a) = 0 := by linear_combination hcon
  rcases mul_eq_zero.mp hfac with h' | h'
  · have heq : b = a := sub_eq_zero.mp h'
    exact h heq.symm
  · exact hsum h'

/-- Compositional asymmetry makes the complementary-frequency ratios distinct. -/
private theorem lambda_injective (π : Fin 4 → ℝ)
    (h : CompositionallyAsymmetric π) :
    Function.Injective (fun i => (π i)⁻¹ * π i.rev) := by
  obtain ⟨hpos, h03, h12, hr1, hr2⟩ := h
  have div_form : ∀ a b : ℝ, a⁻¹ * b = b / a := fun a b => by
    rw [div_eq_mul_inv, mul_comm]
  have e0 : (π 0)⁻¹ * π 3 ≠ (π 3)⁻¹ * π 0 := by
    rw [div_form, div_form]
    exact div_ne_div_of_ne (π 0) (π 3) (hpos 0) (hpos 3) h03
  have e1 : (π 1)⁻¹ * π 2 ≠ (π 2)⁻¹ * π 1 := by
    rw [div_form, div_form]
    exact div_ne_div_of_ne (π 1) (π 2) (hpos 1) (hpos 2) h12
  have e2 : (π 3)⁻¹ * π 0 ≠ (π 2)⁻¹ * π 1 := by
    rwa [div_form, div_form]
  have e3 : (π 3)⁻¹ * π 0 ≠ (π 1)⁻¹ * π 2 := by
    rwa [div_form, div_form]
  have e4 : (π 0)⁻¹ * π 3 ≠ (π 1)⁻¹ * π 2 := by
    rw [div_form, div_form]
    have g1 : π 3 / π 0 = (π 0 / π 3)⁻¹ := (inv_div _ _).symm
    have g2 : π 2 / π 1 = (π  1 / π 2)⁻¹ := (inv_div _ _).symm
    rw [g1, g2]
    exact inv_injective.ne hr1
  have e5 : (π 0)⁻¹ * π 3 ≠ (π 2)⁻¹ * π 1 := by
    rw [div_form, div_form]
    have g1 : π 3 / π 0 = (π 0 / π 3)⁻¹ := (inv_div _ _).symm
    have g2 : π 1 / π 2 = (π 2 / π 1)⁻¹ := (inv_div _ _).symm
    rw [g1, g2]
    exact inv_injective.ne hr2
  have r0 : (0 : Fin 4).rev = 3 := by decide
  have r1 : (1 : Fin 4).rev = 2 := by decide
  have r2 : (2 : Fin 4).rev = 1 := by decide
  have r3 : (3 : Fin 4).rev = 0 := by decide
  have h4 : ∀ a : Fin 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
    intro a
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  intro a b hab
  rcases h4 a with rfl | rfl | rfl | rfl
  · rcases h4 b with rfl | rfl | rfl | rfl
    · rfl
    · simp only [r0, r1] at hab
      exact absurd hab e4
    · simp only [r0, r2] at hab
      exact absurd hab e5
    · simp only [r0, r3] at hab
      exact absurd hab e0
  · rcases h4 b with rfl | rfl | rfl | rfl
    · simp only [r1, r0] at hab
      exact absurd hab (Ne.symm e4)
    · rfl
    · simp only [r1, r2] at hab
      exact absurd hab e1
    · simp only [r1, r3] at hab
      exact absurd hab (Ne.symm e3)
  · rcases h4 b with rfl | rfl | rfl | rfl
    · simp only [r2, r0] at hab
      exact absurd hab (Ne.symm e5)
    · simp only [r2, r1] at hab
      exact absurd hab (Ne.symm e1)
    · rfl
    · simp only [r2, r3] at hab
      exact absurd hab (Ne.symm e2)
  · rcases h4 b with rfl | rfl | rfl | rfl
    · simp only [r3, r0] at hab
      exact absurd hab (Ne.symm e0)
    · simp only [r3, r1] at hab
      exact absurd hab e3
    · simp only [r3, r2] at hab
      exact absurd hab e2
    · rfl

/-- An invertible matrix intertwining `diagonal lam` with `diagonal lam'`, where `lam` is
injective, has exactly one nonzero entry in each row, at an injective column `σ i`. -/
private theorem monomial_of_intertwine (U : Matrix (Fin 4) (Fin 4) ℝ)
    (lam lam' : Fin 4 → ℝ) (hU : IsUnit U.det)
    (hlam : Function.Injective lam)
    (h : U * Matrix.diagonal lam = Matrix.diagonal lam' * U) :
    ∃ σ : Fin 4 → Fin 4, Function.Injective σ ∧
      ∀ i, U i (σ i) ≠ 0 ∧ ∀ j, U i j = if j = σ i then U i (σ i) else 0 := by
  have hentry : ∀ i j, U i j * lam j = lam' i * U i j := by
    intro i j
    have h' := congrArg (fun M => M i j) h
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at h'
  have hex : ∀ i, ∃ j, U i j ≠ 0 := by
    intro i
    by_contra hcon
    push Not at hcon
    have h1 : (U * U⁻¹) i i = 1 := by
      rw [Matrix.mul_nonsing_inv U hU, Matrix.one_apply_eq]
    have h2 : (U * U⁻¹) i i = 0 := by
      rw [Matrix.mul_apply]
      simp only [hcon, zero_mul, Finset.sum_const_zero]
    rw [h1] at h2
    exact one_ne_zero h2
  have huniq : ∀ i j₁ j₂, U i j₁ ≠ 0 → U i j₂ ≠ 0 → j₁ = j₂ := by
    intro i j₁ j₂ h₁ h₂
    have e1 := hentry i j₁
    have e2 := hentry i j₂
    have f1 : lam j₁ = lam' i := by
      rw [mul_comm (lam' i) (U i j₁)] at e1
      exact mul_left_cancel₀ h₁ e1
    have f2 : lam j₂ = lam' i := by
      rw [mul_comm (lam' i) (U i j₂)] at e2
      exact mul_left_cancel₀ h₂ e2
    exact hlam (f1.trans f2.symm)
  choose σ hσ using hex
  refine ⟨σ, ?_, ?_⟩
  · have hUW : ∀ a b, (U * U⁻¹) a b = U a (σ a) * U⁻¹ (σ a) b := by
      intro a b
      rw [Matrix.mul_apply]
      have hterm : ∀ j, U a j * U⁻¹ j b
          = if j = σ a then U a (σ a) * U⁻¹ (σ a) b else 0 := by
        intro j
        by_cases hj : j = σ a
        · subst hj
          rw [ite_eq_left rfl]
        · have h0 : U a j = 0 := by
            by_contra hc
            exact hj (huniq a j (σ a) hc (hσ a))
          rw [h0, zero_mul, ite_eq_right hj]
      have hcongr : (∑ j, U a j * U⁻¹ j b)
          = ∑ j, (if j = σ a then U a (σ a) * U⁻¹ (σ a) b else 0) :=
        Finset.sum_congr rfl (fun j _ => hterm j)
      rw [hcongr]
      exact Fintype.sum_ite_eq' (σ a) (fun _ => U a (σ a) * U⁻¹ (σ a) b)
    intro i₁ i₂ h12
    by_contra hne
    have hne' : i₂ ≠ i₁ := fun h => hne h.symm
    have e1 : U i₁ (σ i₁) * U⁻¹ (σ i₁) i₁ = 1 := by
      rw [← hUW i₁ i₁, Matrix.mul_nonsing_inv U hU, Matrix.one_apply_eq]
    have e2 : U i₂ (σ i₂) * U⁻¹ (σ i₂) i₁ = 0 := by
      rw [← hUW i₂ i₁, Matrix.mul_nonsing_inv U hU, Matrix.one_apply]
      rw [ite_eq_right hne']
    rw [← h12] at e2
    have hW : U⁻¹ (σ i₁) i₁ ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at e1
      exact zero_ne_one e1
    have hU0 : U i₂ (σ i₁) = 0 := by
      rcases mul_eq_zero.mp e2 with h' | h'
      · exact h'
      · exact absurd h' hW
    rw [h12] at hU0
    exact (hσ i₂) hU0
  · intro i
    refine ⟨hσ i, fun j => ?_⟩
    by_cases hj : j = σ i
    · subst hj
      rw [ite_eq_left rfl]
    · have h0 : U i j = 0 := by
        by_contra hc
        exact hj (huniq i j (σ i) hc (hσ i))
      rw [h0, ite_eq_right hj]

/-- Row sums of a product with a stochastic right factor. -/
private theorem rowsum_mul (X Y : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4)
    (hY : ∀ k, ∑ j, Y k j = 1) : ∑ j, (X * Y) i j = ∑ k, X i k := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hY, mul_one]

/-- A sum against a single-spike row collapses to the spike. -/
private theorem sum_if_mul_const (σ : Fin 4 → Fin 4) (i : Fin 4) (c : ℝ)
    (X : Fin 4 → ℝ) :
    ∑ k, (if k = σ i then c else 0) * X k = c * X (σ i) := by
  have hterm : ∀ k, (if k = σ i then c else 0) * X k
      = if k = σ i then c * X k else 0 := by
    intro k
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  exact Fintype.sum_ite_eq' (σ i) (fun k => c * X k)

-- `hπ_sum` and `hπ'_sum` are normalization hypotheses of the frozen statement,
-- unused by the proof: identifiability holds without normalization.
set_option linter.unusedVariables false in
/-- In a two-taxon discrete Markov model, invertible strand-symmetric stochastic
transitions and a compositionally asymmetric root distribution are identifiable
from the joint leaf distribution, up to one common permutation of hidden root states.
The eight allowed permutations commute with nucleotide complementation: they may
exchange the complementary pairs and independently exchange the states within each pair.
Only root indices (the transition matrices' rows) are permuted; leaf indices stay fixed.

Source: Benjamin D. Kaehler, "Full Reconstruction of Non-Stationary Strand-Symmetric
Models on Rooted Phylogenies", arXiv:1610.05057 (2016), Section 3, Definitions 3.1–3.2
and Lemma 3.1, https://doi.org/10.48550/arXiv.1610.05057. -/
public theorem parameters_identifiable
    (π π' : Fin 4 → ℝ) (Pa Pb Pa' Pb' : Matrix (Fin 4) (Fin 4) ℝ)
    (hπ_sum : ∑ i, π i = 1) (hπ_asymmetric : CompositionallyAsymmetric π)
    (hPa_stochastic : Pa ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPb_stochastic : Pb ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPa_symmetric : StrandSymmetric Pa) (hPb_symmetric : StrandSymmetric Pb)
    (hPa_invertible : IsUnit Pa) (hPb_invertible : IsUnit Pb)
    (hπ'_sum : ∑ i, π' i = 1) (hπ'_asymmetric : CompositionallyAsymmetric π')
    (hPa'_stochastic : Pa' ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPb'_stochastic : Pb' ∈ Matrix.rowStochastic ℝ (Fin 4))
    (hPa'_symmetric : StrandSymmetric Pa') (hPb'_symmetric : StrandSymmetric Pb')
    (hPa'_invertible : IsUnit Pa') (hPb'_invertible : IsUnit Pb')
    (hjoint : Pb.transpose * Matrix.diagonal π * Pa =
      Pb'.transpose * Matrix.diagonal π' * Pa') :
    ∃ σ : Equiv.Perm (Fin 4), Commute σ Fin.revPerm ∧
      (∀ i, π' i = π (σ i)) ∧
      (∀ i j, Pa' i j = Pa (σ i) j) ∧
      (∀ i j, Pb' i j = Pb (σ i) j) := by
  have hAdet : IsUnit Pa.det := (Matrix.isUnit_iff_isUnit_det Pa).mp hPa_invertible
  have hBdet : IsUnit Pb.det := (Matrix.isUnit_iff_isUnit_det Pb).mp hPb_invertible
  have hA'det : IsUnit Pa'.det := (Matrix.isUnit_iff_isUnit_det Pa').mp hPa'_invertible
  have hπpos : ∀ i, 0 < π i := hπ_asymmetric.1
  have hπ'pos : ∀ i, 0 < π' i := hπ'_asymmetric.1
  have hParows : ∀ k, ∑ j, Pa k j = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.mp hPa_stochastic).2
  have hPa'rows : ∀ k, ∑ j, Pa' k j = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.mp hPa'_stochastic).2
  have hPbrows : ∀ k, ∑ j, Pb k j = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.mp hPb_stochastic).2
  have hPb'rows : ∀ k, ∑ j, Pb' k j = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.mp hPb'_stochastic).2
  have hK : Pa⁻¹ * Matrix.diagonal (fun i => (π i)⁻¹ * π i.rev) * Pa
      = Pa'⁻¹ * Matrix.diagonal (fun i => (π' i)⁻¹ * π' i.rev) * Pa' := by
    have h1 := key_conj Pa Pb π hAdet hBdet hπpos
      (comm_of_symmetric Pa hPa_symmetric).symm
      (comm_transpose_of_comm Pb (comm_of_symmetric Pb hPb_symmetric))
    have h2 := key_conj Pa' Pb' π' hA'det
      ((Matrix.isUnit_iff_isUnit_det Pb').mp hPb'_invertible) hπ'pos
      (comm_of_symmetric Pa' hPa'_symmetric).symm
      (comm_transpose_of_comm Pb' (comm_of_symmetric Pb' hPb'_symmetric))
    rw [hjoint] at h1
    rw [h1] at h2
    exact h2
  set U : Matrix (Fin 4) (Fin 4) ℝ := Pa' * Pa⁻¹ with hUdef
  have hUdet : IsUnit U.det := by
    have hUunit : IsUnit U := by
      rw [hUdef]
      exact hPa'_invertible.mul (isUnit_inv_of_isUnit_det Pa hAdet)
    exact (Matrix.isUnit_iff_isUnit_det U).mp hUunit
  have hInter : U * Matrix.diagonal (fun i => (π i)⁻¹ * π i.rev)
      = Matrix.diagonal (fun i => (π' i)⁻¹ * π' i.rev) * U := by
    rw [hUdef]
    exact intertwine_of_conj Pa Pa' _ _ hAdet hA'det hK
  obtain ⟨σ, hσinj, hσchar⟩ := monomial_of_intertwine U _ _
    hUdet (lambda_injective π hπ_asymmetric) hInter
  have hUrowsum : ∀ i, ∑ j, U i j = 1 := by
    intro i
    have hA'eq : Pa' = U * Pa := by
      rw [hUdef]
      exact (Matrix.nonsing_inv_mul_cancel_right Pa Pa' hAdet).symm
    have h1 : ∑ j, (U * Pa) i j = 1 := by
      rw [← hA'eq]
      exact hPa'rows i
    rwa [rowsum_mul U Pa i hParows] at h1
  have hc : ∀ i, U i (σ i) = 1 := by
    intro i
    have h1 := hUrowsum i
    have h2 : ∑ j, U i j = U i (σ i) := by
      have hU1 : ∀ k, U i k = (if k = σ i then U i (σ i) else 0) * 1 := by
        intro k
        rw [(hσchar i).2 k, mul_one]
      rw [Finset.sum_congr rfl (fun k _ => hU1 k)]
      calc ∑ k, (if k = σ i then U i (σ i) else 0) * 1
          = U i (σ i) * 1 := sum_if_mul_const σ i (U i (σ i)) (fun _ => 1)
        _ = U i (σ i) := mul_one _
    rw [h2] at h1
    exact h1
  have hUone : ∀ i k, U i k = if k = σ i then 1 else 0 := by
    intro i k
    rw [(hσchar i).2 k, hc i]
  have hA'eq : Pa' = U * Pa := by
    rw [hUdef]
    exact (Matrix.nonsing_inv_mul_cancel_right Pa Pa' hAdet).symm
  have hA'entry : ∀ i j, Pa' i j = Pa (σ i) j := by
    intro i j
    have hterm : ∀ k, U i k * Pa k j = if k = σ i then Pa k j else 0 := by
      intro k
      rw [hUone i k, boole_mul]
    rw [hA'eq, Matrix.mul_apply, Finset.sum_congr rfl (fun k _ => hterm k)]
    exact Fintype.sum_ite_eq' (σ i) (fun k => Pa k j)
  have hUS : U * S = S * U := by
    have hA'c : S * Pa' = Pa' * S := comm_of_symmetric Pa' hPa'_symmetric
    have hAinv : S * Pa⁻¹ = Pa⁻¹ * S :=
      comm_inv_of_comm Pa hAdet (comm_of_symmetric Pa hPa_symmetric)
    rw [hUdef]
    calc (Pa' * Pa⁻¹) * S = Pa' * (Pa⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = Pa' * (S * Pa⁻¹) := by rw [← hAinv]
      _ = (Pa' * S) * Pa⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (S * Pa') * Pa⁻¹ := by rw [← hA'c]
      _ = S * (Pa' * Pa⁻¹) := by simp only [Matrix.mul_assoc]
  have hcomm_pt : ∀ i, σ i.rev = (σ i).rev := by
    intro i
    have h := congrArg (fun M => M i (σ i.rev)) hUS
    simp only [mul_S, S_mul, hUone, ite_true] at h
    have hrev : (σ i.rev).rev = σ i := by
      by_contra hc
      rw [ite_eq_right hc] at h
      exact zero_ne_one h
    have h2 := congrArg Fin.rev hrev
    rwa [Fin.rev_rev] at h2
  have hBij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  set σP : Equiv.Perm (Fin 4) := Equiv.ofBijective σ hBij with hσPdef
  have hσP : ∀ i, σP i = σ i := fun i => by simp [hσPdef]
  have hComm : Commute σP Fin.revPerm := by
    have hEq : σP * Fin.revPerm = Fin.revPerm * σP := by
      apply Equiv.ext
      intro i
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Fin.revPerm_apply,
        Fin.revPerm_apply, hσP, hσP]
      exact hcomm_pt i
    exact hEq
  have hUU : U * U.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hterm : ∀ k, U i k * U.transpose k j
        = if k = σ i then (if σ i = σ j then (1 : ℝ) else 0) else 0 := by
      intro k
      rw [hUone i k, Matrix.transpose_apply, hUone j k]
      by_cases hk : k = σ i
      · subst hk
        simp only [ite_true, one_mul]
      · simp only [hk, ite_false, zero_mul]
    have hcongr : (∑ k, U i k * U.transpose k j)
        = ∑ k, (if k = σ i then (if σ i = σ j then (1 : ℝ) else 0) else 0) :=
      Finset.sum_congr rfl (fun k _ => hterm k)
    rw [hcongr]
    have hsum : (∑ k, (if k = σ i then (if σ i = σ j then (1 : ℝ) else 0) else 0))
        = (if σ i = σ j then (1 : ℝ) else 0) :=
      Fintype.sum_ite_eq' (σ i) (fun _ => if σ i = σ j then (1 : ℝ) else 0)
    rw [hsum]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have h2 : σ i ≠ σ j := fun h => hij (hσinj h)
      rw [ite_eq_right h2, ite_eq_right hij]
  set V : Matrix (Fin 4) (Fin 4) ℝ := Pb' * Pb⁻¹ with hVdef
  have hB'eq : Pb' = V * Pb := by
    rw [hVdef]
    exact (Matrix.nonsing_inv_mul_cancel_right Pb Pb' hBdet).symm
  have hD : Matrix.diagonal π = V.transpose * Matrix.diagonal π' * U := by
    have hJ : Pb.transpose * Matrix.diagonal π * Pa
        = Pb.transpose * (V.transpose * Matrix.diagonal π' * U) * Pa := by
      rw [hjoint, hB'eq, hA'eq, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have hBTdet : IsUnit Pb.transpose.det := by
      rwa [Matrix.det_transpose]
    exact cancel_middle Pb.transpose _ _ Pa hBTdet hAdet hJ
  have hDU : Matrix.diagonal π * U.transpose
      = V.transpose * Matrix.diagonal π' := by
    have h := congrArg (· * U.transpose) hD
    simp only [Matrix.mul_assoc] at h
    rw [hUU, mul_one] at h
    exact h
  have hDUentry : ∀ i j, π i * U.transpose i j = V.transpose i j * π' j := by
    intro i j
    have h := congrArg (fun M => M i j) hDU
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hVTentry : ∀ i j, V.transpose i j = if i = σ j then π i / π' j else 0 := by
    intro i j
    have hUT : U.transpose i j = if i = σ j then 1 else 0 := by
      rw [Matrix.transpose_apply, hUone j i]
    have e := hDUentry i j
    rw [hUT] at e
    by_cases hij : i = σ j
    · rw [ite_eq_left hij] at e
      rw [ite_eq_left hij]
      rw [mul_one] at e
      exact (eq_div_iff_mul_eq (ne_of_gt (hπ'pos j))).mpr e.symm
    · rw [ite_eq_right hij] at e
      rw [ite_eq_right hij]
      rw [mul_zero] at e
      rcases mul_eq_zero.mp e.symm with h' | h'
      · exact h'
      · exact absurd h' (ne_of_gt (hπ'pos j))
  have hVentry : ∀ i j, V i j = if j = σ i then π j / π' i else 0 := by
    intro i j
    have h := hVTentry j i
    rwa [Matrix.transpose_apply] at h
  have hVrowsum : ∀ i, ∑ j, V i j = 1 := by
    intro i
    have h1 : ∑ j, (V * Pb) i j = 1 := by
      rw [← hB'eq]
      exact hPb'rows i
    rwa [rowsum_mul V Pb i hPbrows] at h1
  have hπ' : ∀ i, π' i = π (σ i) := by
    intro i
    have h1 := hVrowsum i
    have hsum : ∑ j, V i j = π (σ i) / π' i := by
      rw [Finset.sum_congr rfl (fun j _ => hVentry i j)]
      exact Fintype.sum_ite_eq' (σ i) (fun j => π j / π' i)
    rw [hsum] at h1
    have heq : π (σ i) = π' i := by
      rwa [div_eq_one_iff_eq (ne_of_gt (hπ'pos i))] at h1
    exact heq.symm
  have hVU : ∀ i j, V i j = U i j := by
    intro i j
    rw [hVentry i j, hUone i j]
    by_cases hij : j = σ i
    · rw [ite_eq_left hij, ite_eq_left hij, hij, ← hπ' i, div_self (ne_of_gt (hπ'pos i))]
    · rw [ite_eq_right hij, ite_eq_right hij]
  have hB'entry : ∀ i j, Pb' i j = Pb (σ i) j := by
    intro i j
    have hterm : ∀ k, V i k * Pb k j = if k = σ i then Pb k j else 0 := by
      intro k
      rw [hVU i k, hUone i k, boole_mul]
    rw [hB'eq, Matrix.mul_apply, Finset.sum_congr rfl (fun k _ => hterm k)]
    exact Fintype.sum_ite_eq' (σ i) (fun k => Pb k j)
  refine ⟨σP, hComm, ?_, ?_, ?_⟩
  · intro i
    rw [hσP]
    exact hπ' i
  · intro i j
    rw [hσP]
    exact hA'entry i j
  · intro i j
    rw [hσP]
    exact hB'entry i j

end WantedExt.Biology.StrandSymmetricIdentifiabilityWanted
