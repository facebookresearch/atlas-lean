/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import MathlibExt.Analysis.SpecialFunctions.ModifiedBesselFirstKind
public import MathlibExt.Physics.CardyWeight

/-! # The Cardy weight and the vacuum action -/

open MeasureTheory
open scoped ENNReal

namespace WantedExt.Physics

@[expose] public section

/-- For real or complex $g$, if $t \mapsto \rho_c(t)\, g(t)$ is integrable on $(0, \infty)$, the
value is the negative of its integral there. -/
noncomputable def cardyVacuumAction {𝕜 : Type*} [RCLike 𝕜] (c : ℝ) (g : ℝ → 𝕜)
    (_hg : IntegrableOn (fun t => cardyDensity c t • g t) (Set.Ioi 0)) : 𝕜 :=
  -(∫ t in Set.Ioi (0 : ℝ), cardyDensity c t • g t)

end

end WantedExt.Physics
