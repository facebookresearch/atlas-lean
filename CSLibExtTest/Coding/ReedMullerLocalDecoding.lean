/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Coding.ReedMullerLocalDecoding

/-!
# Tests for local decoding of Reed–Muller codes along lines

The line through a point and itself is that point, Newton–Hensel lifting starts from the
advice as a constant, and the local decoder returns the advice at the advice point.
-/

namespace CSLibExtTest.Coding.ReedMullerLocalDecoding

open Polynomial Cslib.CodingTheory.ReedMuller

variable {F : Type*} [Field F] [Fintype F]

/-- The line through a point and itself is that point. -/
example (m : ℕ) (x : Fin m → F) : linePoints m x x = {x} := by
  classical
  ext w
  simp [linePoints, eq_comm]

/-- Newton–Hensel lifting starts from the advice as a constant polynomial. -/
example (B : F[X][X]) (t b : F) : henselApprox B t b 0 = C b := rfl

/-- At the advice point, the local decoder returns the advice. -/
example (m d D : ℕ) (chart : Finset (Fin m → F) → (F →ᵃ[F] (Fin m → F)))
    (interpolate : (F → F) → F[X][X]) (g : (Fin m → F) → F) (x : Fin m → F) (b : F) :
    localDecode m d D chart interpolate g x x b = some b := by
  simp [localDecode]

/-- With no interpolant, there are no Sudan candidates. -/
example (d D : ℕ) (y : F → F) : sudanCandidates d D y 0 = ∅ := by
  simp [sudanCandidates]

end CSLibExtTest.Coding.ReedMullerLocalDecoding
