/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-!
# Event-related fMRI design and estimable contrasts

A contrast is constant on coefficient vectors with the same prediction exactly when it vanishes
on the design's null space. The proof compares a null direction with zero and takes the difference
of coefficient vectors with equal predictions; no full column rank is required.

Source of the setting and of the block example, not of the general criterion: C. R. Pernet,
"Misconceptions in the use of the General Linear Model applied to functional MRI", Frontiers in
Neuroscience 8 (2014), Introduction, Equations (1)–(4), and "Model parameterization, parameter
estimates, and T-values", Figure 2, https://doi.org/10.3389/fnins.2014.00001.
-/

@[expose] public section

namespace Domains.Biology.EventRelatedFMRI

open scoped Matrix

/-- **Identifiable contrasts vanish on the design's null space.** For a finite real design `X`,
a contrast `c` is identifiable from the mean voxel signal if and only if it vanishes on every
null direction of `X`: its value is constant on all coefficient vectors giving the same
prediction. No full column rank is required.

In event-related fMRI, the intended application, `X` is the design matrix, whose columns
describe the experimental conditions, most often modelled by convolution with a haemodynamic
response function, and the time series `y` of one voxel is modelled as `X *ᵥ β` plus an error `ε`.

Source of the setting and of the block example, not of the general criterion: C. R. Pernet,
"Misconceptions in the use of the General Linear Model applied to functional MRI", Frontiers in
Neuroscience 8 (2014), Introduction, Equations (1)–(4), and "Model parameterization, parameter
estimates, and T-values", Figure 2, https://doi.org/10.3389/fnins.2014.00001. -/
public theorem contrastIdentifiable_iff_vanishes_on_kernel
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (c : Fin p → ℝ) :
    (∀ β γ : Fin p → ℝ, X *ᵥ β = X *ᵥ γ → c ⬝ᵥ β = c ⬝ᵥ γ) ↔
      (∀ v : Fin p → ℝ, X *ᵥ v = 0 → c ⬝ᵥ v = 0)
    := by
  constructor
  · intro h v hv
    simpa only [dotProduct_zero] using h v 0 (hv.trans (Matrix.mulVec_zero X).symm)
  · intro h β γ hβγ
    have hv : X *ᵥ (β - γ) = 0 := by
      rw [Matrix.mulVec_sub, hβγ, sub_self]
    exact sub_eq_zero.mp ((dotProduct_sub c β γ).symm.trans (h (β - γ) hv))

end Domains.Biology.EventRelatedFMRI
