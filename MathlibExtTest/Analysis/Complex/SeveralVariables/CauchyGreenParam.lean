/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.CauchyGreenParam

@[expose] public section

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.CauchyGreenParam

open _root_.Complex MathlibExt.Analysis.Complex.HartogsWanted Set

noncomputable section

-- In one variable, the Wirtinger derivative along `1` is `∂/∂z̄`.
example (f : ℂ → ℂ) (z : ℂ) : barDerivAlong f 1 z = barDeriv f z := barDerivAlong_one f z

-- A holomorphic function of two variables has vanishing `∂/∂z̄ⱼ`.
example (z : Fin 2 → ℂ) (j : Fin 2) :
    barDerivAlong (fun z : Fin 2 → ℂ => z 0 * z 1) (Pi.single j 1) z = 0 := by
  refine barDerivAlong_eq_zero_of_differentiableAt ?_ _
  fun_prop

-- `∂/∂z̄ᵢ` and `∂/∂z̄ⱼ` commute on `C²` functions.
example {f : (Fin 2 → ℂ) → ℂ} (hf : ContDiff ℝ 2 f) (z : Fin 2 → ℂ) (i j : Fin 2) :
    barDerivAlong (barDerivAlong f (Pi.single j 1)) (Pi.single i 1) z =
      barDerivAlong (barDerivAlong f (Pi.single i 1)) (Pi.single j 1) z :=
  barDerivAlong_comm hf.contDiffAt _ _

/-- A smooth bump on `ℂ`, supported in the disc of radius `2`. -/
def paramBump : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩

/-- The family `p ↦ (w ↦ p · χ(w))` of compactly supported data, for the bump `χ`. -/
def bumpFamily (p w : ℂ) : ℂ := p * (paramBump w : ℂ)

theorem contDiff_bumpFamily : ContDiff ℝ (⊤ : ℕ∞) ↿bumpFamily := by
  have hχ : ContDiff ℝ (⊤ : ℕ∞) (fun w : ℂ => (paramBump w : ℂ)) :=
    ofRealCLM.contDiff.comp paramBump.contDiff
  exact contDiff_fst.mul (hχ.comp contDiff_snd)

theorem bumpFamily_eq_zero (p : ℂ) (_ : p ∈ (univ : Set ℂ)) (w : ℂ)
    (hw : w ∉ Metric.closedBall (0 : ℂ) 2) : bumpFamily p w = 0 := by
  have : paramBump w = 0 := paramBump.zero_of_le_dist (by
    simp only [Metric.mem_closedBall, not_le] at hw
    simpa [paramBump] using hw.le)
  simp [bumpFamily, this]

-- The transform depends smoothly on the parameter and solves `∂u/∂z̄ = bumpFamily p`.
example : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℂ × ℂ => cauchyGreenTransform (bumpFamily q.1) q.2)
    (univ ×ˢ univ) :=
  contDiffOn_cauchyGreenTransform_param isOpen_univ (isCompact_closedBall 0 2) bumpFamily_eq_zero
    contDiff_bumpFamily.contDiffOn

example (p z : ℂ) : barDeriv (cauchyGreenTransform (bumpFamily p)) z = bumpFamily p z :=
  barDeriv_cauchyGreenTransform_param (isCompact_closedBall 0 2) bumpFamily_eq_zero
    (contDiff_bumpFamily.of_le (by exact_mod_cast le_top)).contDiffOn (mem_univ p) z

-- The family is holomorphic in the parameter: its `∂/∂p̄` vanishes.
theorem barDerivAlong_bumpFamily (p w : ℂ) : barDerivAlong ↿bumpFamily (1, 0) (p, w) = 0 := by
  have hχ : Differentiable ℝ (fun w : ℂ => (paramBump w : ℂ)) :=
    (ofRealCLM.contDiff.comp (paramBump.contDiff (n := 1))).differentiable one_ne_zero
  have hq : ↿bumpFamily = fun q : ℂ × ℂ => q.1 * (paramBump q.2 : ℂ) := rfl
  have hχq : DifferentiableAt ℝ (fun q : ℂ × ℂ => (paramBump q.2 : ℂ)) (p, w) :=
    (hχ w).comp (p, w) (differentiableAt_snd (𝕜 := ℝ) (p := (p, w)))
  rw [hq, barDerivAlong_fun_mul (f := fun q : ℂ × ℂ => q.1)
      (differentiableAt_fst (𝕜 := ℝ) (p := (p, w))) hχq,
    barDerivAlong_eq_zero_of_differentiableAt (differentiableAt_fst (𝕜 := ℂ) (p := (p, w)))]
  have h2 : barDerivAlong (fun q : ℂ × ℂ => (paramBump q.2 : ℂ)) (1, 0) (p, w) = 0 := by
    have := barDerivAlong_comp_clm (ContinuousLinearMap.snd ℂ ℂ ℂ)
      (f := fun w => (paramBump w : ℂ)) (x := (p, w)) (hχ w) (1, 0)
    simpa [barDerivAlong_zero_right] using this
  simp [h2]

-- Hence the transform is holomorphic in the parameter too.
example (p z : ℂ) :
    barDerivAlong (fun q : ℂ × ℂ => cauchyGreenTransform (bumpFamily q.1) q.2) (1, 0) (p, z) =
      0 := by
  rw [barDerivAlong_cauchyGreenTransform_param isOpen_univ (isCompact_closedBall 0 2)
    bumpFamily_eq_zero (contDiff_bumpFamily.of_le (by exact_mod_cast le_top)).contDiffOn
    (mem_univ p) z (1, 0)]
  simp [barDerivAlong_bumpFamily, cauchyGreenTransform_apply]

-- Conjugate-linearity in the direction.
example (f : ℂ × ℂ → ℂ) (x : ℂ × ℂ) :
    barDerivAlong f (I • (1, 0)) x = -I * barDerivAlong f (1, 0) x := by
  rw [barDerivAlong_smul_right, Complex.conj_I]

end

end MathlibExtTest.Analysis.Complex.SeveralVariables.CauchyGreenParam
