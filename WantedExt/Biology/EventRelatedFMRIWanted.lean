/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

/-! # Event-related fMRI design and estimable contrasts -/

@[expose] public section

namespace WantedExt.Biology.EventRelatedFMRIWanted

open scoped Matrix

/-- **Identifiable contrasts vanish on the design's null space.** For a finite real design `X`,
a contrast `c` is identifiable from the mean voxel signal if and only if it vanishes on every
null direction of `X`: its value is constant on all coefficient vectors giving the same
prediction. No full column rank is required.

In event-related fMRI, the intended application, with a specified causal, linear time-invariant
response `h`, condition columns are predicted measurement responses
`X i j = ∑ k, h (t i - e j k)`. The complete design includes nuisance columns and an intercept
when appropriate. In the model `y = X *ᵥ β + ε`, mean-zero error makes `X *ᵥ β` the mean signal;
it does not imply temporal independence.

Source of the setting and of the block example, not of the general criterion: C. R. Pernet,
"Misconceptions in the use of the General Linear Model applied to functional MRI", Frontiers in
Neuroscience 8 (2014), Introduction, Equations (1)–(4), and "Model parameterization, parameter
estimates, and T-values", Figure 2, https://doi.org/10.3389/fnins.2014.00001. -/
public theorem_wanted contrastIdentifiable_iff_vanishes_on_kernel
    (n p : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (c : Fin p → ℝ) :
    (∀ β γ : Fin p → ℝ, X *ᵥ β = X *ᵥ γ → c ⬝ᵥ β = c ⬝ᵥ γ) ↔
      (∀ v : Fin p → ℝ, X *ᵥ v = 0 → c ⬝ᵥ v = 0)

end WantedExt.Biology.EventRelatedFMRIWanted
