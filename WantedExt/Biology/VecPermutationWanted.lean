/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Domains.Biology.Ecology.Leslie

@[expose] public section

namespace WantedExt.Biology.VecPermutationWanted

open Matrix
open scoped BigOperators Kronecker

/-- **Vec-permutation matrix.** The vec-permutation matrix `K = ∑_{i,j} E_ij ⊗ E_ijᵀ`, with
`E_ij` the `s × ω` matrix unit. It reindexes a population vector `vec N`, indexed by age × stage,
by stage × age.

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

/-- **The vec-permutation matrix transposes and is orthogonal.** For every `s × ω` matrix `N`,
`vec Nᵀ = K vec N`, and `Kᵀ K = I` and `K Kᵀ = I`.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eq. (4) and Box 2, for
`vec Nᵀ = K vec N`; the orthogonality of `K` is not stated there,
https://doi.org/10.1002/ecm.1306. -/
public theorem_wanted vecPerm_spec (s ω : ℕ) :
    (∀ N : Matrix (Fin s) (Fin ω) ℝ, vec Nᵀ = vecPerm s ω *ᵥ vec N) ∧
    (vecPerm s ω)ᵀ * vecPerm s ω = 1 ∧ vecPerm s ω * (vecPerm s ω)ᵀ = 1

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
public theorem_wanted ageStageProjection_blockLeslie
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
            (if a.val + 1 = ω ∧ b = a then U b i k else 0)

/-- **Age and stage marginals of the population vector.** For every `s × ω` population matrix
`N`, `(I_ω ⊗ 1_sᵀ) vec N` is the marginal age distribution `j ↦ ∑_i N_ij`, and
`(1_ωᵀ ⊗ I_s) vec N` is the marginal stage distribution `i ↦ ∑_j N_ij`. Both are instances of
Roth's identity `vec (R N C) = (Cᵀ ⊗ R) vec N` (Mathlib's `Matrix.kronecker_mulVec_vec`).

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Box 1, Eqs. (26)–(27),
https://doi.org/10.1002/ecm.1306. -/
public theorem_wanted ageStage_marginals (s ω : ℕ) :
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ
        (fun (_ : Fin 1) (_ : Fin s) => (1 : ℝ))) *ᵥ vec N =
          fun p => ∑ i, N i p.1) ∧
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((fun (_ : Fin 1) (_ : Fin ω) => (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ vec N =
          fun p => ∑ j, N p.2 j)

end WantedExt.Biology.VecPermutationWanted
