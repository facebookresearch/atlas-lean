/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.ConfigurationModelSIR

namespace ConfigurationModelSIRTest

open WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

/-- A perfect matching has no fixed half-edge. -/
example {n : ℕ} {d : Fin n → ℕ} (σ : Matching d) (h : HalfEdge d) : σ.1 h ≠ h :=
  (σ.2 h).1

/-- `count c x` counts the vertices in state `c`. -/
example {n : ℕ} (c : Fin 3) (x : Fin n → Fin 3) :
    count c x = (Finset.univ.filter fun i => x i = c).card :=
  rfl

/-- Off the diagonal, the SIR rate matrix is the single-transition rate. -/
example {n : ℕ} (M : Fin n → Fin n → ℕ) (β ρ : ℝ) (x y : Fin n → Fin 3) (h : y ≠ x) :
    sirRateMatrix M β ρ x y = jumpRate M β ρ x y := by
  simp [sirRateMatrix, h]

end ConfigurationModelSIRTest
