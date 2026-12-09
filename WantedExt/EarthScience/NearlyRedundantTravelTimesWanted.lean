/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import PhyslibExt.EarthScience.InversionNullspace

@[expose] public section

open scoped Matrix

namespace EarthScience

/-- Two fixed rays with lengths `(1, 1)` and `(1, 1 + ε)`, for `ε > 0`,
uniquely recover positive cell slownesses from exact travel times. For exact
times, the recovered second slowness is `(t₂ - t₁) / ε` and the first is `t₁`
minus the second. Changing only the second observation by any real `δ`
changes the recovered model by `(-δ / ε, δ / ε)`; both components remain
strictly positive exactly when `-ε * s₂ < δ < ε * s₁`. Lengths, slownesses,
and times are numerical real values in km, s/km, and seconds; the prescribed
rays have the same phase.

The sources give the travel-time model and the fixed-matrix perturbation
identity; they do not state the component formulas or the strict positivity
interval for these two rays.

Sources: KAUST, [Straight Ray Tomography Example](https://csim.kaust.edu.sa/files/SeismicInversion/Chapter.Tomo/lab.tomo1/lab1.html),
Objective and Background; [Geophysics for Practicing Geoscientists, Travel times](https://gpg.geosci.xyz/content/seismic/traveltimes.html);
Driscoll and Braun, [Fundamentals of Numerical Computation, §2.8](https://tobydriscoll.net/fnc-julia/linsys/condition-number.html),
the fixed-matrix perturbation calculation preceding Definition 2.8.1. -/
theorem_wanted nearly_redundant_travel_time_recovery
    (s₁ s₂ ε : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hε : 0 < ε) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1 + ε]
    let t := Matrix.mulVec A ![s₁, s₂]
    t 0 = s₁ + s₂ ∧
    t 1 = s₁ + (1 + ε) * s₂ ∧
    (∃ r : Fin 2 → ℝ,
      Matrix.mulVec A r = t ∧
      r 1 = (t 1 - t 0) / ε ∧
      r 0 = t 0 - r 1 ∧
      (∀ q : Fin 2 → ℝ, Matrix.mulVec A q = t → q = r)) ∧
    (∀ δ : ℝ, ∃ r : Fin 2 → ℝ,
      Matrix.mulVec A r = ![t 0, t 1 + δ] ∧
      (∀ q : Fin 2 → ℝ, Matrix.mulVec A q = ![t 0, t 1 + δ] → q = r) ∧
      r - ![s₁, s₂] = ![-δ / ε, δ / ε] ∧
      ((0 < r 0 ∧ 0 < r 1) ↔ -ε * s₂ < δ ∧ δ < ε * s₁))

end EarthScience
