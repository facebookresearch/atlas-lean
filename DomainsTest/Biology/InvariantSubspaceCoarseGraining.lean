/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.InvariantSubspaceCoarseGraining
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Eigenspace.Matrix

/-!
# Tests for invariant-subspace coarse-graining of a transition matrix

A three-cell chain (two mixing cells, one absorbing) compressed to two macrostates checks
every conclusion: the compression equals the coarse chain, the weights do not matter,
projection commutes with propagation, one and zero are in the spectrum, rows sum to one, and
the compression is row-stochastic.
-/

namespace DomainsTest.Biology.InvariantSubspaceCoarseGraining

open Matrix Domains.Biology.InvariantSubspaceCoarseGraining

/-- A three-cell chain: the first two cells mix uniformly, the third is absorbing. -/
private noncomputable def Pex : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 1]

/-- Memberships of two macrostates: the first two cells are pure, the third is split. -/
private noncomputable def χex : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1, 0; 0, 1; 1 / 2, 1 / 2]

/-- The coarse chain on the two macrostates. -/
private noncomputable def Λex : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 / 2, 1 / 2; 1 / 2, 1 / 2]

private theorem hPex : Pex ∈ rowStochastic ℝ (Fin 3) := by
  rw [mem_rowStochastic]
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp only [Pex] <;> norm_num
  · ext i
    fin_cases i <;>
      simp only [Pex, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.one_apply] <;>
      norm_num

private theorem hχex : Function.Injective χex.mulVec := by
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [χex, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  norm_num at h0 h1
  exact funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)

private theorem hInvex : Pex * χex = χex * Λex := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Pex, χex, Λex, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two] <;>
    norm_num

private theorem hDdiagex : (1 : Matrix (Fin 3) (Fin 3) ℝ) = diagonal (diag 1) := by
  rw [Matrix.diag_one]
  exact Matrix.diagonal_one.symm

private theorem hpartex : χex *ᵥ 1 = 1 := by
  ext i
  fin_cases i <;>
    simp only [χex, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply] <;>
    norm_num

/-- The coarse-graining theorem applied to the three-cell example. -/
private theorem coarse :
    let P_c := invariantCompression Pex 1 χex
    let S := LinearMap.range (χex.map (algebraMap ℝ ℂ)).mulVecLin
    P_c = Λex ∧
      (∀ D' : Matrix (Fin 3) (Fin 3) ℝ,
        D'.PosDef → D' = diagonal (diag D') → invariantCompression Pex D' χex = P_c) ∧
      (∀ (ρ : Fin 3 → ℝ) (t : ℕ),
        (ρ ᵥ* (Pex ^ t)) ᵥ* χex = (ρ ᵥ* χex) ᵥ* (P_c ^ t)) ∧
      (∃ f : S →ₗ[ℂ] S,
        (∀ v : S, (f v : Fin 3 → ℂ) = (Pex.map (algebraMap ℝ ℂ)) *ᵥ (v : Fin 3 → ℂ)) ∧
          spectrum ℂ (P_c.map (algebraMap ℝ ℂ)) = spectrum ℂ f) ∧
      (χex *ᵥ 1 = 1 →
        (∀ i : Fin 2, ∑ j : Fin 2, P_c i j = 1) ∧
          ((∀ i j : Fin 2, 0 ≤ P_c i j) → P_c ∈ rowStochastic ℝ (Fin 2))) :=
  invariantSubspaceCoarseGraining
    3 2 (by norm_num) (by norm_num) Pex 1 χex Λex hPex Matrix.PosDef.one hDdiagex
    hχex hInvex

/-- The compression equals `Λ`: off-diagonal entry check. -/
example : (invariantCompression Pex 1 χex) 0 1 = 1 / 2 := by
  rw [coarse.1, Λex]
  norm_num

/-- The compression does not depend on the weights: doubling and tripling two of them. -/
example : invariantCompression Pex (diagonal ![1, 2, 3]) χex
    = invariantCompression Pex 1 χex :=
  coarse.2.1 (diagonal ![1, 2, 3])
    (Matrix.PosDef.diagonal (by intro i; fin_cases i <;> simp))
    (by rw [Matrix.diag_diagonal])

/-- Projection commutes with one propagation step from the first cell. -/
example : ((![1, 0, 0] ᵥ* (Pex ^ 1)) ᵥ* χex) = ![1 / 2, 1 / 2] := by
  rw [coarse.2.2.1, coarse.1]
  ext j
  fin_cases j <;>
    simp only [χex, Λex, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_two, pow_one] <;>
    norm_num

/-- The constant cell vector lies in the complexified column space. -/
private theorem hmem1 : ((χex.map (algebraMap ℝ ℂ)).mulVecLin ![1, 1] : Fin 3 → ℂ)
    = ![1, 1, 1] := by
  ext i
  fin_cases i <;> simp [χex, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] ; norm_num

/-- The constant cell vector, as an element of the invariant subspace. -/
private noncomputable def v1 :
    ↥(LinearMap.range (χex.map (algebraMap ℝ ℂ)).mulVecLin) :=
  ⟨![1, 1, 1], LinearMap.mem_range.mpr ⟨![1, 1], hmem1⟩⟩

private theorem hv1_coe : (v1 : Fin 3 → ℂ) = ![1, 1, 1] := rfl

/-- The chain fixes the constant vector. -/
private theorem hact1 : (Pex.map (algebraMap ℝ ℂ)) *ᵥ ![1, 1, 1] = ![1, 1, 1] := by
  ext i
  fin_cases i <;> simp [Pex, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail] <;> norm_num

private theorem hne1 : (![1, 1, 1] : Fin 3 → ℂ) ≠ 0 := by
  intro hcon
  have h0 := congrFun hcon 0
  simp at h0

/-- One is in the spectrum of the compression. -/
example : (1 : ℂ) ∈ spectrum ℂ ((invariantCompression Pex 1 χex).map (algebraMap ℝ ℂ)) := by
  obtain ⟨f, hf, hspec⟩ := coarse.2.2.2.1
  rw [hspec]
  apply Module.End.HasEigenvalue.mem_spectrum
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v1) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have hfv : (f v1 : Fin 3 → ℂ) = ![1, 1, 1] := by rw [hf, hv1_coe, hact1]
    have h1v : (1 : ℂ) • v1 = v1 := one_smul ℂ v1
    apply Subtype.ext
    rw [hfv, h1v, hv1_coe]
  · intro hcon
    apply hne1
    have hcon' := congrArg (fun w : ↥(LinearMap.range (χex.map (algebraMap ℝ ℂ)).mulVecLin) =>
      (w : Fin 3 → ℂ)) hcon
    rw [hv1_coe] at hcon'
    simp at hcon'

/-- The difference of the first two cells lies in the complexified column space. -/
private theorem hmem0 : ((χex.map (algebraMap ℝ ℂ)).mulVecLin ![1, -1] : Fin 3 → ℂ)
    = ![1, -1, 0] := by
  ext i
  fin_cases i <;> simp [χex, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

/-- The cell difference, as an element of the invariant subspace. -/
private noncomputable def v0 :
    ↥(LinearMap.range (χex.map (algebraMap ℝ ℂ)).mulVecLin) :=
  ⟨![1, -1, 0], LinearMap.mem_range.mpr ⟨![1, -1], hmem0⟩⟩

private theorem hv0_coe : (v0 : Fin 3 → ℂ) = ![1, -1, 0] := rfl

/-- The chain kills the cell difference. -/
private theorem hact0 : (Pex.map (algebraMap ℝ ℂ)) *ᵥ ![1, -1, 0] = 0 := by
  ext i
  fin_cases i <;> simp [Pex, Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

private theorem hne0 : (![1, -1, 0] : Fin 3 → ℂ) ≠ 0 := by
  intro hcon
  have h0 := congrFun hcon 0
  simp at h0

/-- Zero is in the spectrum of the compression. -/
example : (0 : ℂ) ∈ spectrum ℂ ((invariantCompression Pex 1 χex).map (algebraMap ℝ ℂ)) := by
  obtain ⟨f, hf, hspec⟩ := coarse.2.2.2.1
  rw [hspec]
  apply Module.End.HasEigenvalue.mem_spectrum
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := v0) ⟨?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff]
    have hfv : (f v0 : Fin 3 → ℂ) = 0 := by rw [hf, hv0_coe, hact0]
    have h0v : (0 : ℂ) • v0 = 0 := zero_smul ℂ v0
    apply Subtype.ext
    simp [hfv, h0v]
  · intro hcon
    apply hne0
    have hcon' := congrArg (fun w : ↥(LinearMap.range (χex.map (algebraMap ℝ ℂ)).mulVecLin) =>
      (w : Fin 3 → ℂ)) hcon
    rw [hv0_coe] at hcon'
    simp at hcon'

/-- Every row of the compression sums to one. -/
example : ∀ i : Fin 2, ∑ j : Fin 2, (invariantCompression Pex 1 χex) i j = 1 :=
  (coarse.2.2.2.2 hpartex).1

/-- The compression is a Markov transition matrix. -/
example : invariantCompression Pex 1 χex ∈ rowStochastic ℝ (Fin 2) :=
  (coarse.2.2.2.2 hpartex).2 (by
    rw [coarse.1]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Λex] <;> norm_num)

end DomainsTest.Biology.InvariantSubspaceCoarseGraining
