/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Vec
public import Domains.Biology.Ecology.Leslie
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Vec-permutation matrix and age-by-stage projection matrices

This file proves the three main identities for Caswell et al.'s age-by-stage demographic
projection framework:
* `vecPerm_spec`: the vec-permutation matrix `K` satisfies `vec Nᵀ = K *ᵥ vec N` and is orthogonal.
* `ageStageProjection_blockLeslie`: under standard age-advancement (`D_i`) and offspring-age
  (`H_i`) matrices, `Ã = Kᵀ 𝔻 K 𝕌 + Kᵀ ℍ K 𝔽` has the block-Leslie form.
* `ageStage_marginals`: `(I_ω ⊗ 1_sᵀ) vec N` and `(1_ωᵀ ⊗ I_s) vec N` recover the age and stage
  marginals of `N`.

## References

* H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
  "Age × stage-classified demographic analysis: a comprehensive approach",
  Ecological Monographs 88(4) (2018), 560–584, https://doi.org/10.1002/ecm.1306.
-/

@[expose] public section

namespace WantedExt.Biology.VecPermutationWanted

open Matrix
open scoped BigOperators Kronecker

/-- **Vec-permutation matrix.** The vec-permutation matrix `K = ∑_{i,j} E_ij ⊗ E_ijᵀ`, with
`E_ij` the `s × ω` matrix unit.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eq. (4) and Box 2,
https://doi.org/10.1002/ecm.1306. -/
noncomputable def vecPerm (s ω : ℕ) : Matrix (Fin s × Fin ω) (Fin ω × Fin s) ℝ :=
  ∑ i, ∑ j, let E : Matrix (Fin s) (Fin ω) ℝ := single i j 1; E ⊗ₖ Eᵀ

/-- The **age-by-stage projection matrix** `Ã = Kᵀ 𝔻 K 𝕌 + Kᵀ ℍ K 𝔽`, where `K` is the
vec-permutation matrix and `𝕌 = ∑_j E_jj ⊗ U_j`, `𝔽 = ∑_j E_jj ⊗ F_j`, `𝔻 = ∑_i E_ii ⊗ D_i`
and `ℍ = ∑_i E_ii ⊗ H_i` are the block-diagonal matrices of the age-specific stage transitions
`U_j`, the age-specific fertilities `F_j`, the stage-specific age advancement `D_i` and the
stage-specific offspring age assignment `H_i`.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eqs. (1)–(4), (10)–(13) and Box 2,
https://doi.org/10.1002/ecm.1306. -/
noncomputable def ageStageProjection (s ω : ℕ)
    (U F : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (D H : Fin s → Matrix (Fin ω) (Fin ω) ℝ) :
    Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
  let K := vecPerm s ω
  let Ubar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
    ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ U j
  let Fbar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
    ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ F j
  let Dbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
    ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ D i
  let Hbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
    ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ H i
  Kᵀ * Dbar * K * Ubar + Kᵀ * Hbar * K * Fbar

private lemma vecPerm_apply (s ω : ℕ) (p : Fin s × Fin ω) (q : Fin ω × Fin s) :
    vecPerm s ω p q = if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0 := by
  rcases p with ⟨i, j⟩
  rcases q with ⟨a, b⟩
  simp only [vecPerm, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.single_apply]
  trans ∑ i' : Fin s, ∑ j' : Fin ω, if i' = i ∧ j' = a ∧ i' = b ∧ j' = j then (1 : ℝ) else 0
  · refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
    by_cases h1 : i' = i ∧ j' = a <;> by_cases h2 : i' = b ∧ j' = j <;> simp [h1, h2]
  · by_cases h : i = b ∧ j = a
    · rcases h with ⟨rfl, rfl⟩
      simp only [and_self, ite_true]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ => ?_
        simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [h, ite_false]
      refine Finset.sum_eq_zero fun i' _ => Finset.sum_eq_zero fun j' _ => ?_
      have hne : ¬(i' = i ∧ j' = a ∧ i' = b ∧ j' = j) := by
        rintro ⟨rfl, rfl, rfl, rfl⟩
        exact h ⟨rfl, rfl⟩
      simp [hne]

private lemma blockDiag_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix κ κ ℝ) (p q : ι × κ) :
    (∑ i, (single i i (1 : ℝ)) ⊗ₖ M i) p q = if p.1 = q.1 then M p.1 p.2 q.2 else 0 := by
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single_apply]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ i) h
  · simp only [hij, ite_false]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : ¬(k = i ∧ k = j) := by rintro ⟨rfl, rfl⟩; exact hij rfl
    simp [hne]

private lemma vecPerm_conj_blockDiag_mul (s ω : ℕ)
    (M : Fin s → Matrix (Fin ω) (Fin ω) ℝ) (N : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (a b : Fin ω) (i k : Fin s) :
    ((vecPerm s ω)ᵀ * (∑ r, (single r r (1 : ℝ)) ⊗ₖ M r) * vecPerm s ω *
      (∑ j, (single j j (1 : ℝ)) ⊗ₖ N j)) (a, i) (b, k) = M i a b * N b i k := by
  have hconj : ∀ (x y : Fin ω × Fin s),
      ((vecPerm s ω)ᵀ * (∑ r, (single r r (1 : ℝ)) ⊗ₖ M r) * vecPerm s ω) x y =
        if x.2 = y.2 then M x.2 x.1 y.1 else 0 := by
    intro ⟨x1, x2⟩ ⟨y1, y2⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, vecPerm_apply, blockDiag_apply]
    rw [Finset.sum_eq_single (y2, y1)]
    · simp only [and_self, ite_true, mul_one]
      rw [Finset.sum_eq_single (x2, x1)]
      · simp
      · intro ⟨r1, r2⟩ _ hr
        have hne : ¬(r1 = x2 ∧ r2 = x1) := fun ⟨h1, h2⟩ => hr (Prod.ext h1 h2)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨q1, q2⟩ _ hq
      have hne : ¬(q1 = y2 ∧ q2 = y1) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.mul_apply, hconj, blockDiag_apply]
  rw [Finset.sum_eq_single (b, i)]
  · simp
  · intro ⟨b', k'⟩ _ hbk
    by_cases h1 : i = k' <;> by_cases h2 : b' = b
    · exact absurd (Prod.ext h2 h1.symm) hbk
    · simp [h2]
    · simp [h1]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The vec-permutation matrix transposes and is orthogonal.** For every `s × ω` matrix `N`,
`vec Nᵀ = K vec N`, and `Kᵀ K = I` and `K Kᵀ = I`.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eq. (4) and Box 2, for
`vec Nᵀ = K vec N`; the orthogonality of `K` is not stated there,
https://doi.org/10.1002/ecm.1306. -/
public theorem vecPerm_spec (s ω : ℕ) :
    (∀ N : Matrix (Fin s) (Fin ω) ℝ, vec Nᵀ = vecPerm s ω *ᵥ vec N) ∧
    (vecPerm s ω)ᵀ * vecPerm s ω = 1 ∧ vecPerm s ω * (vecPerm s ω)ᵀ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro N
    ext ⟨i, j⟩
    simp only [mulVec, dotProduct, vecPerm_apply]
    rw [Finset.sum_eq_single (j, i)]
    · simp [vec]
    · intro ⟨a, b⟩ _ hab
      have hne : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => hab (Prod.ext h2.symm h1.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, vecPerm_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (b, a)]
    · by_cases h : (a, b) = (a', b')
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : ¬(b = b' ∧ a = a') := fun ⟨h1, h2⟩ => h (Prod.ext h2 h1)
        simp [h, hne]
    · intro ⟨i, j⟩ _ hij
      have hne : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => hij (Prod.ext h1 h2)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, vecPerm_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (j, i)]
    · by_cases h : (i, j) = (i', j')
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
      · have hne : ¬(i' = i ∧ j' = j) := fun ⟨h1, h2⟩ => h (Prod.ext h1.symm h2.symm)
        simp [h, hne]
    · intro ⟨a, b⟩ _ hab
      have hne : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => hab (Prod.ext h2.symm h1.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Block-Leslie form of the age-by-stage projection matrix.** Let `U_j, F_j ≥ 0`. If every
`D_i` has ones on the subdiagonal and in the `(ω, ω)` corner and zeros elsewhere, and every `H_i`
has ones in its first row and zeros elsewhere, then the age-by-stage projection matrix is the
block-Leslie matrix: its `(a, b)` block is `F_b` in the first block row, `U_b` on the block
subdiagonal and `U_ω` in the `(ω, ω)` block, and `0` elsewhere; with one age class, fertility and
terminal survival add.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eqs. (6), (7) and (14),
https://doi.org/10.1002/ecm.1306. -/
public theorem ageStageProjection_blockLeslie
    (s ω : ℕ) (U F : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (D H : Fin s → Matrix (Fin ω) (Fin ω) ℝ)
    (hU : ∀ j i k, 0 ≤ U j i k) (hF : ∀ j i k, 0 ≤ F j i k)
    (hD : ∀ i, D i =
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ : Fin ω => 0) (fun _ => 1) +
        (of fun (a b : Fin ω) => if a.val + 1 = ω ∧ b = a then (1 : ℝ) else 0))
    (hH : ∀ i, H i =
      MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ => 1) (fun _ => 0)) :
    ∀ (a b : Fin ω) (i k : Fin s),
      ageStageProjection s ω U F D H (a, i) (b, k) =
        MathlibExt.Biology.Ecology.Leslie.leslieMatrix
          (fun j => F j i k) (fun j => U j i k) a b +
            (if a.val + 1 = ω ∧ b = a then U b i k else 0) := by
  have _ : (∀ j i k, 0 ≤ U j i k) ∧ (∀ j i k, 0 ≤ F j i k) := ⟨hU, hF⟩
  intro a b i k
  simp only [ageStageProjection, Matrix.add_apply, vecPerm_conj_blockDiag_mul, hD i, hH i,
    MathlibExt.Biology.Ecology.Leslie.leslieMatrix, Matrix.of_apply]
  split_ifs <;> ring

/-- **Age and stage marginals of the population vector.** For every `s × ω` population matrix
`N`, `(I_ω ⊗ 1_sᵀ) vec N` is the marginal age distribution `j ↦ ∑_i N_ij`, and
`(1_ωᵀ ⊗ I_s) vec N` is the marginal stage distribution `i ↦ ∑_j N_ij`. Both are instances of
Roth's identity `vec (R N C) = (Cᵀ ⊗ R) vec N` (Mathlib's `Matrix.kronecker_mulVec_vec`).

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Box 1, Eqs. (26)–(27),
https://doi.org/10.1002/ecm.1306. -/
public theorem ageStage_marginals (s ω : ℕ) :
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ
        (fun (_ : Fin 1) (_ : Fin s) => (1 : ℝ))) *ᵥ vec N =
          fun p => ∑ i, N i p.1) ∧
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((fun (_ : Fin 1) (_ : Fin ω) => (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ vec N =
          fun p => ∑ j, N p.2 j) := by
  refine ⟨fun N => ?_, fun N => ?_⟩
  · ext ⟨j, z⟩
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp [Matrix.kroneckerMap, Matrix.one_apply, vec]
    · intro j' _ hj'
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [Matrix.kroneckerMap, Matrix.one_apply, Ne.symm hj']
    · intro h; exact absurd (Finset.mem_univ j) h
  · ext ⟨z, i⟩
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [Matrix.kroneckerMap, Matrix.one_apply, vec]
    · intro i' _ hi'
      simp [Matrix.kroneckerMap, Matrix.one_apply, Ne.symm hi']
    · intro h; exact absurd (Finset.mem_univ i) h

end WantedExt.Biology.VecPermutationWanted
