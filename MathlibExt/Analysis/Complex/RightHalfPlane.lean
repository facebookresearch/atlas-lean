/-
Copyright (c) 2025 Auguste Poiroux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Auguste Poiroux, Chris Birkbeck
-/
/-
Attribution and modification notice (Apache License 2.0, Section 4): this file is adapted
from
`SpherePacking/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean`
in thefundamentaltheor3m/Sphere-Packing-Lean
(https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef.
Changes made: ported to Lean 4.36 and Mathlib fc4f59e5; moved `Complex.rightHalfPlane` and
`Complex.isOpen_rightHalfPlane` here from
`MathlibExt/Geometry/SpherePacking/MagicFunction/Dim8/g/IntegralLemmas.lean`.
-/
module

public import Mathlib.Analysis.Complex.Basic

/-!
# The right half-plane

The open right half-plane `{u : ℂ | 0 < u.re}` and its openness.
-/

namespace Complex

/-- The open right half-plane `{u : ℂ | 0 < u.re}`. -/
@[expose] public def rightHalfPlane : Set ℂ := {u : ℂ | 0 < u.re}

/-- The right half-plane is an open subset of `ℂ`. -/
public lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane := by
  unfold rightHalfPlane; exact isOpen_lt continuous_const Complex.continuous_re

end Complex
