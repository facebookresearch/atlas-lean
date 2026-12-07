/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.HartogsCodimTwo

@[expose] public section

open Set Metric

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables

/-! A function holomorphic on a ball of `ℂ³` minus the line `{z₀ = z₁ = 0}` extends uniquely to the
whole ball. -/

example {f : (Fin 3 → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1 \ {z | z 0 = 0 ∧ z 1 = 0})) :
    ∃! F : (Fin 3 → ℂ) → ℂ, (DifferentiableOn ℂ F (ball 0 1) ∧
      EqOn F f (ball 0 1 \ {z | z 0 = 0 ∧ z 1 = 0})) ∧ ∀ x ∉ ball (0 : Fin 3 → ℂ) 1, F x = 0 :=
  existsUnique_zeroOutside_differentiableOn_eqOn_diff_codimTwo_pi isOpen_ball hf

/-! The extension on all of `ℂ × ℂ × E`, for a function holomorphic off `{z₀ = z₁ = 0}`. -/

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : ℂ × ℂ × E → ℂ} (hf : DifferentiableOn ℂ f (univ \ codimTwoLocus E)) :
    ∃ F : ℂ × ℂ × E → ℂ, Differentiable ℂ F ∧ EqOn F f (codimTwoLocus E)ᶜ := by
  obtain ⟨F, hFd, hFf⟩ := exists_differentiableOn_eqOn_diff_codimTwo isOpen_univ hf
  exact ⟨F, differentiableOn_univ.1 hFd, fun x hx => hFf ⟨mem_univ x, hx⟩⟩

/-! Continuous functions agreeing off the subspace of codimension two agree everywhere. -/

example {E : Type*} [NormedAddCommGroup E] {F G : ℂ × ℂ × E → ℂ} (hF : Continuous F)
    (hG : Continuous G) (h : EqOn F G (codimTwoLocus E)ᶜ) : F = G :=
  funext fun x => eqOn_of_eqOn_diff_codimTwo isOpen_univ hF.continuousOn hG.continuousOn
    (fun _ hy => h hy.2) (mem_univ x)

end MathlibExtTest.SeveralComplexVariables
