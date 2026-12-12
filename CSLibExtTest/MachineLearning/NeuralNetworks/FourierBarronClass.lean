/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.NeuralNetworks.FourierBarronClass
import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory Complex
open scoped ENNReal RealInnerProductSpace
open CSLibExt.MachineLearning.NeuralNetworks.FourierBarron

namespace CSLibExtTest.MachineLearning.NeuralNetworks.FourierBarron

variable {d : ℕ}

/-! ### The character -/

/-- At the origin the character vanishes, so the representation reads `f 0 = f 0`. -/
example (ω : EuclideanSpace ℝ (Fin d)) : character 0 ω = 0 := character_zero ω

/-- The character is bounded by `2`, which is what makes the integrand integrable. -/
example (x ω : EuclideanSpace ℝ (Fin d)) : ‖character x ω‖ ≤ 2 := norm_character_le x ω

/-- At the zero frequency the character vanishes too, for every point. -/
example (x : EuclideanSpace ℝ (Fin d)) : character x 0 = 0 := by
  simp [character]

/-! ### Constants and the classes -/

/-- A constant function has Fourier Barron constant `0`. -/
example (r c : ℝ) : fourierBarronConstant r (fun _ : EuclideanSpace ℝ (Fin d) => c) = 0 :=
  fourierBarronConstant_const r c

/-- Hence it lies in the class of every bound, including `Γ_0`. -/
example (r c : ℝ) : (fun _ : EuclideanSpace ℝ (Fin d) => c) ∈ fourierBarronClass 0 r :=
  const_mem_fourierBarronClass 0 r c

/-- The classes grow with the bound. -/
example (r : ℝ) :
    (fourierBarronClass 1 r : Set (EuclideanSpace ℝ (Fin d) → ℝ)) ⊆ fourierBarronClass 2 r :=
  fourierBarronClass_mono (by norm_num) r

/-- A function with no representation has constant `∞`, so it is in no class with a finite
bound. -/
example {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) (F : EuclideanSpace ℝ (Fin d) → ℂ),
      ¬ IsFourierRepresentation r f μ F) :
    fourierBarronConstant r f = ∞ := by
  unfold fourierBarronConstant
  simp [h]

/-! ### The spectral bound -/

/-- The page's last clause: an inverse Fourier integral of an integrable `g` has Fourier Barron
constant at most the first moment of `g`. -/
example {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable g volume) (hr : 0 ≤ r)
    (hf : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ r →
      (f x : ℂ) = ∫ ω, Complex.exp (Complex.I * (⟪ω, x⟫ : ℝ)) * g ω) :
    fourierBarronConstant r f ≤ ∫⁻ ω, ENNReal.ofReal (‖ω‖ * ‖g ω‖) :=
  fourierBarronConstant_le_lintegral hg hf hr

/-- A vanishing spectral density gives a representation of first moment `0`. -/
example {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsFourierRepresentation r f volume (fun _ => 0)) :
    fourierBarronConstant r f = 0 := by
  refine le_antisymm ?_ bot_le
  have := fourierBarronConstant_le h
  simpa [firstMoment] using this

/-- A representation puts its function in the class of its first moment. -/
example {r : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → ℂ} (h : IsFourierRepresentation r f μ F) :
    f ∈ fourierBarronClass (firstMoment μ F) r :=
  mem_fourierBarronClass h le_rfl

end CSLibExtTest.MachineLearning.NeuralNetworks.FourierBarron
