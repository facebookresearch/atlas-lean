/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Analytic.NilpotentTaylorEvaluation
meta import Mathlib.Tactic.Ring

/-!
# Tests for analytic Taylor evaluation as nilpotent evaluation

In the one-variable truncation of order `2` over a complete field of characteristic zero, the
nilpotent evaluation of the Taylor series of `y ↦ y 0 * y 0` at `3`, at the displacement of
`3 + X 0`, is `9 + 6 X 0 + X 0 ^ 2`, computed through the analytic Taylor evaluation.
-/

open MvPolynomial hiding X
open MvPolynomial.TruncatedTotalDegree

namespace MathlibExtTest.Analysis.Analytic.NilpotentTaylorEvaluation

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- The coordinate function `y ↦ y i` as a function analytic at `x`. -/
abbrev coord {σ : Type*} [Fintype σ] (x : σ → 𝕜) (i : σ) : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 x :=
  ⟨fun y ↦ y i, (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : σ ↦ 𝕜) i).analyticAt x⟩

/-- The point `3 + X 0` of the one-variable truncation of order `2`. -/
noncomputable abbrev w : Fin 1 → TruncatedTotalDegree (Fin 1) 𝕜 2 :=
  fun _ ↦ algebraMap 𝕜 _ 3 + X 0

example {σ A : Type*} [Fintype σ] [CommRing A] [Algebra 𝕜 A] (ε : A →ₐ[𝕜] 𝕜) {k : ℕ}
    (hε : RingHom.ker ε ^ (k + 1) = ⊥) (v : σ → A)
    (f : analyticAtSubalgebra 𝕜 (σ → 𝕜) 𝕜 (fun i ↦ ε (v i))) :
    ε.analyticTaylorEval hε v f =
      MvPowerSeries.nilpotentEvalAlgHom (RingHom.ker ε) ⟨k + 1, hε⟩
        (fun i ↦ v i - algebraMap 𝕜 A (ε (v i))) (fun i ↦ by simp)
        (mvTaylorSeries f fun i ↦ ε (v i)) :=
  AlgHom.analyticTaylorEval_eq_nilpotentEvalAlgHom ε hε v f

/-- The nilpotent evaluation of the Taylor series of `y ↦ y 0 * y 0` at the displacement of
`3 + X 0` in order `2` is `9 + 6 X 0 + X 0 ^ 2`. -/
example : MvPowerSeries.nilpotentEvalAlgHom (RingHom.ker augmentation)
    ⟨2 + 1, ker_augmentation_pow_succ⟩
    (fun i ↦ w (𝕜 := 𝕜) i - algebraMap 𝕜 _ (augmentation (w (𝕜 := 𝕜) i))) (fun i ↦ by simp)
    (mvTaylorSeries (coord (fun i ↦ augmentation (w (𝕜 := 𝕜) i)) 0 * coord _ 0 :
      analyticAtSubalgebra 𝕜 (Fin 1 → 𝕜) 𝕜 _) fun i ↦ augmentation (w (𝕜 := 𝕜) i)) =
      algebraMap 𝕜 _ 9 + 6 • X 0 + X 0 ^ 2 := by
  refine (AlgHom.analyticTaylorEval_eq_nilpotentEvalAlgHom augmentation ker_augmentation_pow_succ
    w (coord _ 0 * coord _ 0)).symm.trans ?_
  rw [map_mul, AlgHom.analyticTaylorEval_coord]
  simp only [w, nsmul_eq_mul, map_ofNat]
  ring

end MathlibExtTest.Analysis.Analytic.NilpotentTaylorEvaluation
