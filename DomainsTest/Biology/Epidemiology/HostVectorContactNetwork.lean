/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.HostVectorContactNetwork
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the host–vector contact network `𝓜 = [[0, L], [M, 0]]`: with two groups,
`L = Dᵀ` and `M = D` for `D = [[1, 0], [1, 1]]` make `𝓜` irreducible, so the hypotheses of the
spectral clause are satisfiable and `L M`, `M L` get positive eigenvectors (non-vacuity witness);
the network of `[[0, C], [C, 0]]` is two disjoint cycles; a vanishing row of `L` rules out every
positive `v`; with one group, `L = M = (1)` gives an irreducible `𝓜` with `ρ(𝓜)² = 1`, and
`L = M = (0)` a reducible `𝓜`, in line with Mathlib's convention that the `1 × 1` zero matrix is
reducible. -/

open Matrix

namespace DomainsTest.Biology.Epidemiology.HostVectorContactNetwork

open Domains.Biology.Epidemiology.HostVectorContactNetwork

/-! ### Two groups: `L = Dᵀ`, `M = D` -/

private theorem D_nonneg : ∀ i j, 0 ≤ (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Non-vacuity witness.** For `L = Dᵀ` and `M = D`, the contact network is strongly connected,
so the spectral clause applies: `L M` has a right eigenvector with positive entries for
`ρ(𝓜)²`, and `M L` a left one. -/
example :
    (∃ x : Fin 2 → ℝ, (∀ i, 0 < x i) ∧
      ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 1, 1]) *ᵥ x =
        (spectralRadius ℂ ((fromBlocks 0 (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
          !![1, 0; 1, 1] 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • x) ∧
    ∃ y : Fin 2 → ℝ, (∀ i, 0 < y i) ∧
      y ᵥ* ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 1, 1]ᵀ) =
        (spectralRadius ℂ ((fromBlocks 0 (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
          !![1, 0; 1, 1] 0).map (algebraMap ℝ ℂ))).toReal ^ 2 • y := by
  obtain ⟨-, -, -, hspec, -, -, -, hirr⟩ :=
    contactNetwork_irreducibility (fun i j => D_nonneg j i) D_nonneg
  obtain ⟨-, -, hx, -, -, hy⟩ := hspec hirr
  exact ⟨hx, hy⟩

/-- For `L = Dᵀ` and `M = D`, the condition on positive vectors holds for `v = (1, 1)`. -/
example : ∀ i, 0 < ((!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *ᵥ fun _ => 1) i := by
  obtain ⟨hiff, hevery, -, -, -, -, -, hirr⟩ :=
    contactNetwork_irreducibility (fun i j => D_nonneg j i) D_nonneg
  exact (hevery.1 (hiff.1 hirr).2 _ fun _ => one_pos).1

/-- In `[[0, C], [C, 0]]` for `C = [[0, 1], [1, 0]]`, host `h₀` has an edge to vector `v₁` only:
the network is the two disjoint cycles `h₀ → v₁ → h₀` and `h₁ → v₀ → h₁`. -/
example : ∀ q, 0 < (fromBlocks 0 !![0, 1; 1, 0] !![0, 1; 1, 0] 0 :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (Sum.inl 0) q ↔ q = Sum.inr 1 := by
  obtain ⟨-, -, -, -, ⟨-, -, hC⟩, -⟩ :=
    contactNetwork_irreducibility (ι := Fin 1) (L := 0) (M := 0) (fun _ _ => le_rfl)
      (fun _ _ => le_rfl)
  intro q
  rw [hC]
  simp

/-- If a row of `L` vanishes, no vector `v` with positive entries makes `L v` and `M v` positive:
here `L = [[1, 0], [0, 0]]` and `M = 1`. -/
example : ¬ ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧
    (∀ i, 0 < ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) i) ∧
    ∀ i, 0 < ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) i := by
  have hL : ∀ i j, 0 ≤ (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hM : ∀ i j, 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  obtain ⟨-, -, hrow, -⟩ := contactNetwork_irreducibility hL hM
  rw [hrow]
  rintro ⟨hLr, -⟩
  exact hLr 1 (by ext j; fin_cases j <;> simp)

/-! ### One group -/

/-- With one group and `L = M = (1)`, `𝓜 = [[0, 1], [1, 0]]` is irreducible and
`ρ(𝓜)² = ρ(L M) = 1`. -/
example : spectralRadius ℂ ((fromBlocks 0 1 1 0 :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).map (algebraMap ℝ ℂ)) ^ 2 = 1 := by
  have hone : ∀ i j, 0 ≤ (1 : Matrix (Fin 1) (Fin 1) ℝ) i j := by
    intro i j
    fin_cases i
    fin_cases j
    simp
  have hirr : (1 : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible :=
    (isIrreducible_iff_exists_pow_pos hone).2 fun i j => ⟨1, one_pos, by
      fin_cases i
      fin_cases j
      simp⟩
  have h := contactNetwork_irreducibility hone hone
  have hM : (fromBlocks 0 1 1 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).IsIrreducible := by
    refine h.1.2 ⟨⟨by rwa [one_mul], by rwa [one_mul]⟩, fun _ => 1, fun _ => one_pos, ?_, ?_⟩ <;>
      · intro i
        fin_cases i
        simp
  rw [(h.2.2.2.1 hM).1, one_mul, Matrix.map_one _ (map_zero _) (map_one _),
    spectrum.spectralRadius_one]

/-- With one group and `L = M = (0)`, `𝓜` is reducible: the rows of `L` and `M` vanish. -/
example : ¬ (fromBlocks 0 0 0 0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).IsIrreducible := by
  have h := contactNetwork_irreducibility (ι := Fin 1) (L := 0) (M := 0) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl)
  rw [h.1, h.2.2.1]
  rintro ⟨-, hL, -⟩
  exact hL 0 rfl

end DomainsTest.Biology.Epidemiology.HostVectorContactNetwork
