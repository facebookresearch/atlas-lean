/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SiegelLattice
public import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for period lattices in `ℂ^g`
-/

@[expose] public section

open Matrix Siegel

namespace MathlibExtTest.Analysis.Complex.SiegelLattice

-- `i · 1` lies in the Siegel upper half-space of every degree.
theorem I_smul_one_mem_upperHalfSpace (g : ℕ) :
    (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∈ upperHalfSpace g := by
  refine ⟨by simp [Matrix.IsSymm], ?_⟩
  have h : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [h]
  exact Matrix.PosDef.one

-- For `τ = i · 1`, the lattice `ℤ^g + i ℤ^g` is discrete, a `ℤ`-lattice in `ℂ^g`, of rank `2g`.
example (g : ℕ) : DiscreteTopology (periodLattice 1 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) :=
  discreteTopology_periodLattice_one (I_smul_one_mem_upperHalfSpace g)

example (g : ℕ) : Module.finrank ℤ (periodLattice 1 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) =
    2 * g :=
  finrank_periodLattice_one (I_smul_one_mem_upperHalfSpace g)

example (g : ℕ) :
    haveI := discreteTopology_periodLattice_one (I_smul_one_mem_upperHalfSpace g)
    IsZLattice ℝ (periodLattice 1 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))) :=
  isZLattice_periodLattice_one (I_smul_one_mem_upperHalfSpace g)

-- Membership: `E m + F n` lies in the period lattice for all integer vectors.
example {g : ℕ} (E F : Matrix (Fin g) (Fin g) ℂ) (m n : Fin g → ℤ) :
    E *ᵥ (fun j ↦ (m j : ℂ)) + F *ᵥ (fun j ↦ (n j : ℂ)) ∈ periodLattice E F :=
  (mem_periodLattice_iff E F _).2 ⟨m, n, rfl⟩

-- In degree one, membership of the Siegel upper half-space is positivity of the imaginary part,
-- and the lattice is `ℤ + τ ℤ` read in the single coordinate.
example (τ : Matrix (Fin 1) (Fin 1) ℂ) (m n : ℤ) :
    (fun _ ↦ (m : ℂ) + n * τ 0 0) ∈ periodLattice 1 τ := by
  refine (mem_periodLattice_iff 1 τ _).2 ⟨fun _ ↦ m, fun _ ↦ n, ?_⟩
  funext i
  fin_cases i
  simp [Matrix.mulVec, dotProduct]
  ring

example (τ : Matrix (Fin 1) (Fin 1) ℂ) (hτ : 0 < (τ 0 0).im) :
    Module.finrank ℤ (periodLattice 1 τ) = 2 :=
  finrank_periodLattice_one ((mem_upperHalfSpace_one_iff τ).2 hτ)

-- The hypothesis on the imaginary part can also be read off a positive quadratic form.
example {g : ℕ} (E F : Matrix (Fin g) (Fin g) ℂ) (hE : IsUnit E.det)
    (hIm : ∀ v : Fin g → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((E⁻¹ * F).map Complex.im *ᵥ v)) :
    Module.finrank ℤ (periodLattice E F) = 2 * g :=
  finrank_periodLattice hE (MetaMathlibExt.Matrix.isUnit_det_of_dotProduct_pos hIm)

-- Degenerate case `g = 0`: the lattice in `ℂ^0` has rank `0`.
example : Module.finrank ℤ (periodLattice (1 : Matrix (Fin 0) (Fin 0) ℂ) 0) = 0 :=
  finrank_periodLattice (by simp) (by simp)

end MathlibExtTest.Analysis.Complex.SiegelLattice
