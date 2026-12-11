/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.EigenpairPerturbation
public import MathlibExt.Analysis.Calculus.SecondDifferential
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Sensitivity of population growth to matrix entries

The two directions `single i j 1` and `single k l 1` distinguish mixed sensitivities from
pure second derivatives. Matrices act on column vectors; `v` represents a row functional.
-/

@[expose] public section

open Matrix Filter ContinuousLinearMap
open scoped Matrix.Norms.Elementwise Topology

namespace PopulationGrowth

variable {n : ℕ}

private noncomputable abbrev action : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap

private theorem pair_single (v u : Fin n → ℝ) (i j : Fin n) :
    v ⬝ᵥ (Matrix.single i j 1 *ᵥ u) = v i * u j := by
  simp [Matrix.single_mulVec_eq, dotProduct_smul, mul_comm]

private theorem pair_two (v w : Fin n → ℝ) (Z : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    v ⬝ᵥ (Matrix.single i j 1 *ᵥ (Z *ᵥ (Matrix.single k l 1 *ᵥ w))) =
      v i * Z j k * w l := by
  rw [pair_single, Matrix.single_mulVec_eq, Matrix.mulVec_smul, Matrix.mulVec_single_one]
  simp [Matrix.col, mul_comm, mul_left_comm]

/-- For a real stage projection matrix `A`, suppose `A w = lam w` and `vᵀ w = 1`.
Let `Z` be its reduced resolvent at `lam`, specified by `(lam I - A) Z = I - w vᵀ`
and `vᵀ Z = 0`. Then the eigenvalue admits a twice continuously differentiable branch `L`
in the matrix increment at zero. It has a locally normalized right eigenvector with base
value `w`; the entry sensitivity is `vᵢ wⱼ`, and the mixed entry sensitivity is
`vᵢ Zⱼₖ wₗ + vₖ Zₗᵢ wⱼ`. For the dominant simple eigenvalue this is the population-growth
sensitivity. No assumption about the other eigenvalues being simple or real is needed.

Sources: E. Shyu and H. Caswell, *Calculating second derivatives of population growth rates
for ecology and evolution* (2014), equations (12)–(25), doi:10.1111/2041-210X.12179;
H. Caswell, *Matrix Population Models*, 2nd ed. (2001), §9.7. The group-inverse entry
formula is derived here, not a literal transcription of equation (25). -/
theorem entry_sensitivities (A Z : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (v w : Fin n → ℝ)
    (hw : A *ᵥ w = lam • w) (hn : v ⬝ᵥ w = 1)
    (hz : (lam • 1 - A) * Z = 1 - vecMulVec w v) (hvz : v ᵥ* Z = 0) :
    ∃ (L : Matrix (Fin n) (Fin n) ℝ → ℝ) (W : Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ),
      L 0 = lam ∧ W 0 = w ∧ ContDiffAt ℝ 2 L 0 ∧ ContDiffAt ℝ 2 W 0 ∧
      (∀ᶠ H in 𝓝 0, (A + H) *ᵥ W H = L H • W H ∧ v ⬝ᵥ W H = 1) ∧
      (∀ i j, fderiv ℝ L 0 (Matrix.single i j 1) = v i * w j) ∧
      ∀ i j k l, fderiv ℝ (fderiv ℝ L) 0 (Matrix.single i j 1) (Matrix.single k l 1) =
        v i * Z j k * w l + v k * Z l i * w j := by
  let T := @action n
  let p := (dotProductBilin ℝ ℝ v).toContinuousLinearMap
  have hZ (u : Fin n → ℝ) : lam • Z *ᵥ u - A *ᵥ Z *ᵥ u = u - (v ⬝ᵥ u) • w := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M *ᵥ u) hz
    simpa [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.vecMulVec_mulVec] using hh
  have hp (u : Fin n → ℝ) : v ⬝ᵥ Z *ᵥ u = 0 := by rw [dotProduct_mulVec, hvz, zero_dotProduct]
  obtain ⟨l, W, l0, W0, hl, hW, eqn, first, second⟩ :=
    EigenpairPerturbation.exists_branch (T A) (T Z) lam w p hw hn hZ hp
  have hl' : ContDiffAt ℝ 2 l (T 0) := by simpa using hl
  have hW' : ContDiffAt ℝ 2 W (T 0) := by simpa using hW
  have dT : fderiv ℝ (⇑T) = fun _ => T := funext fun _ => T.hasFDerivAt.fderiv
  refine ⟨l ∘ T, W ∘ T, by simpa using l0, by simpa using W0,
    hl'.comp 0 T.contDiff.contDiffAt, hW'.comp 0 T.contDiff.contDiffAt, ?_, ?_, ?_⟩
  · have tend : Tendsto T (𝓝 0) (𝓝 0) := by
      simpa using (T.continuous.continuousAt : ContinuousAt (⇑T) 0).tendsto
    filter_upwards [tend eqn] with H hH
    change (T (A + H)) (W (T H)) = l (T H) • W (T H) ∧ p (W (T H)) = 1
    rw [map_add]
    exact hH
  · intro i j
    have dx := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ => M (Matrix.single i j 1))
      ((hl'.differentiableAt (by simp)).hasFDerivAt.comp 0 T.hasFDerivAt).fderiv
    refine dx.trans ?_
    change fderiv ℝ l (T 0) (T (Matrix.single i j 1)) = _
    rw [map_zero]
    exact (first (T (Matrix.single i j 1))).1.trans (pair_single v w i j)
  · intro i j k l'
    refine (SecondDifferential.comp_apply (f := ⇑T) T.contDiff.contDiffAt hl'
      (Matrix.single i j 1) (Matrix.single k l' 1)).trans ?_
    erw [dT, fderiv_const_apply, map_zero, second]
    simp only [zero_apply, map_zero, add_zero]
    exact congrArg₂ (· + ·) (pair_two v w Z i j k l') (pair_two v w Z k l' i j)

end PopulationGrowth
