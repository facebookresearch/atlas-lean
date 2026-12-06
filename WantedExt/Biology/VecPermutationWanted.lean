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

/-- **Vec-permutation construction of the age-by-stage projection matrix.** Rows of a
population matrix are stages and columns are ages; `Matrix.vec` indexes its population vector
by age × stage. The matrix-unit sum `K` permutes this vector to stage × age, with transpose
as inverse. The four demographic block diagonals give survival `Uproj`, fertility `Fproj`, and
projection `Aproj`; powers of `Aproj` give the population trajectory.

For unit age advancement with retention in the terminal class and offspring assigned to the
first age class, each pair of stages gives the existing `leslieMatrix` plus the terminal
survival entry. Thus the first block row contains fertilities, the block subdiagonal contains
survival, and the last diagonal block retains survival. With one age class, fertility and
terminal survival add. Positive stage and age counts make both classifications nonempty.
The aggregation identity gives the age and stage marginals by summing over the other index.

Source: H. Caswell, C. de Vries, N. Hartemink, G. Roth and S. F. van Daalen,
"Age × stage-classified demographic analysis: a comprehensive approach",
Ecological Monographs 88(4) (2018), 560–584, Eqs. (1)–(4), (10)–(14) and Box 2,
https://doi.org/10.1002/ecm.1306. -/
public theorem_wanted vec_permutation_projection
    (s ω : ℕ) [NeZero s] [NeZero ω]
    (U F : Fin ω → Matrix (Fin s) (Fin s) ℝ)
    (D H : Fin s → Matrix (Fin ω) (Fin ω) ℝ)
    (hU : ∀ j i k, 0 ≤ U j i k) (hF : ∀ j i k, 0 ≤ F j i k) :
    let K : Matrix (Fin s × Fin ω) (Fin ω × Fin s) ℝ :=
      ∑ i, ∑ j, let E : Matrix (Fin s) (Fin ω) ℝ := single i j 1; E ⊗ₖ Eᵀ
    let Ubar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
      ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ U j
    let Fbar : Matrix (Fin ω × Fin s) (Fin ω × Fin s) ℝ :=
      ∑ j, (single j j 1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ F j
    let Dbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
      ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ D i
    let Hbar : Matrix (Fin s × Fin ω) (Fin s × Fin ω) ℝ :=
      ∑ i, (single i i 1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ H i
    let Uproj := Kᵀ * Dbar * K * Ubar
    let Fproj := Kᵀ * Hbar * K * Fbar
    let Aproj := Uproj + Fproj
    (∀ N : Matrix (Fin s) (Fin ω) ℝ, vec Nᵀ = K *ᵥ vec N) ∧
    Kᵀ * K = 1 ∧ K * Kᵀ = 1 ∧
    (∀ N₀ : Matrix (Fin s) (Fin ω) ℝ,
      let n := fun t : ℕ => Aproj ^ t *ᵥ vec N₀
      n 0 = vec N₀ ∧ ∀ t, n (t + 1) = Aproj *ᵥ n t) ∧
    ((∀ i, D i =
        MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ : Fin ω => 0) (fun _ => 1) +
          (of fun (a b : Fin ω) => if a.val + 1 = ω ∧ b = a then (1 : ℝ) else 0)) →
      (∀ i, H i =
        MathlibExt.Biology.Ecology.Leslie.leslieMatrix (fun _ => 1) (fun _ => 0)) →
      ∀ (a b : Fin ω) (i k : Fin s),
        Aproj (a, i) (b, k) =
          MathlibExt.Biology.Ecology.Leslie.leslieMatrix
            (fun j => F j i k) (fun j => U j i k) a b +
              (if a.val + 1 = ω ∧ b = a then U b i k else 0)) ∧
    (∀ (r c : ℕ) (R : Matrix (Fin r) (Fin s) ℝ)
      (C : Matrix (Fin ω) (Fin c) ℝ) (N : Matrix (Fin s) (Fin ω) ℝ),
      vec (R * N * C) = (Cᵀ ⊗ₖ R) *ᵥ vec N) ∧
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((1 : Matrix (Fin ω) (Fin ω) ℝ) ⊗ₖ
        (fun (_ : Fin 1) (_ : Fin s) => (1 : ℝ))) *ᵥ vec N =
          fun p => ∑ i, N i p.1) ∧
    (∀ N : Matrix (Fin s) (Fin ω) ℝ,
      ((fun (_ : Fin 1) (_ : Fin ω) => (1 : ℝ)) ⊗ₖ
        (1 : Matrix (Fin s) (Fin s) ℝ)) *ᵥ vec N =
          fun p => ∑ j, N p.2 j)

end WantedExt.Biology.VecPermutationWanted
