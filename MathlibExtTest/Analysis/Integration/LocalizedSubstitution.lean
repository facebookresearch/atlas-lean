/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.LocalizedSubstitution

open Set MeasureTheory Function BoxIntegral LocalizedSubstitution

local notation "S" => Icc (1 : ℝ) 2
local notation "U" => Ioi (0 : ℝ)
local notation "D" => ContinuousLinearMap.id ℝ ℝ
local notation "J" => (Box.mk (ι := Fin 1) (fun _ => (-3 : ℝ)) (fun _ => (3 : ℝ))
  (fun _ => by norm_num))

private theorem onSheet (x : ℝ) (hx : x ∈ S) : HasFDerivWithinAt (fun t : ℝ => |t|) D S x := by
  have H := (hasFDerivAt_id (𝕜 := ℝ) x).hasFDerivWithinAt (s := S)
  exact H.congr (fun _ hy => abs_of_nonneg (by linarith [hy.1]))
    (abs_of_nonneg (by linarith [hx.1]))

-- On the positive sheet, an unnormalized signed input is allowed; no nonnegativity is needed.
example (f : ℝ → ℝ) (hf : support f ⊆ S) :
    (∫ x, (U).indicator (fun t => f |t|) x) = ∫ y, f y := by
  obtain ⟨-, -, hSU, hi, -, him, -⟩ := absolute_fold
  have H := localized_formula volume measurableSet_Icc hSU onSheet hi (him.symm ▸ hf)
  simpa [ContinuousLinearMap.det] using H

-- The whole-line excess in the fold is precisely the contribution from outside [1,2].
example (f : ℝ → ℝ) (hf : support f ⊆ S) (hint : MeasureTheory.Integrable (fun x : ℝ => f |x|)) :
    (∫ x : ℝ, f |x|) = (∫ y, f y) + ∫ x in Sᶜ, f |x| := by
  obtain ⟨-, -, hSU, hi, -, him, -⟩ := absolute_fold
  have H := branch_decomposition (A := fun _ => D) volume measurableSet_Icc onSheet
    (hi.mono hSU) (him.symm ▸ hf) (by simpa [ContinuousLinearMap.det] using hint)
  simpa [ContinuousLinearMap.det] using H

-- With nonnegative data, both implications of the vanishing-excess criterion specialize.
example (f : ℝ → ℝ) (hf : support f ⊆ S) (hpos : ∀ x, 0 ≤ f x)
    (hint : MeasureTheory.Integrable (fun x : ℝ => f |x|)) :
    (∫ x : ℝ, f |x|) = (∫ y, f y) ↔ ∀ᵐ x ∂volume.restrict Sᶜ, f |x| = 0 := by
  obtain ⟨-, -, hSU, hi, -, him, -⟩ := absolute_fold
  have H := unrestricted_eq_iff (A := fun _ => D) volume measurableSet_Icc onSheet
    (hi.mono hSU) (him.symm ▸ hf) (by simpa [ContinuousLinearMap.det] using hint)
    (ae_of_all _ (fun x => mul_nonneg (abs_nonneg _) (hpos |x|)))
  simpa [ContinuousLinearMap.det] using H

-- The disagreement is already a disagreement of *existing* tagged Riemann integrals.
example : let f := (S).indicator (fun _ => (1 : ℝ))
    integral J IntegrationParams.Riemann (fun z => |deriv (fun t : ℝ => |t|) (z 0)| * f |z 0|)
      BoxAdditiveMap.volume ≠ integral J IntegrationParams.Riemann (fun z => f (z 0))
        BoxAdditiveMap.volume := by
  dsimp only
  obtain ⟨h₁, h₂⟩ := tagged_fold
  rw [h₂.integral_eq, h₁.integral_eq]; norm_num
