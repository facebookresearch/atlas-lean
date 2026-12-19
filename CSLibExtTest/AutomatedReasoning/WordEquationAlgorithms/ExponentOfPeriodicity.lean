/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.ExponentOfPeriodicity

/-! # Tests of the exponent of periodicity definitions -/

namespace Cslib.ExponentOfPeriodicityWanted

open Cslib.AutomatedReasoning.StringConstraints

-- A power concatenates its word the given number of times.
example : wordPow [1, 2] 2 = [1, 2, 1, 2] := by decide

example : wordPow [1, 2] 1 = [1, 2] := by decide

example (u : List Nat) : wordPow u 0 = [] := rfl

-- The exponents of a word equation are attained by a length-minimal solution and bound the
-- exponents of every length-minimal solution.
example {α V : Type} (e : WordEq α V) (p : WordEqPeriodicity e) :
    ∃ σ, e.IsLengthMinimal σ ∧ perWord (evalWord σ e.lhs) = p.per :=
  p.per_spec.1

example {α V : Type} (e : WordEq α V) (p : WordEqPeriodicity e) (σ : V → List α)
    (hσ : e.IsLengthMinimal σ) : perWord (evalWord σ e.lhs) ≤ p.per :=
  p.per_spec.2 ⟨σ, hσ, rfl⟩

example {α V : Type} (e : WordEq α V) (p : WordEqPeriodicity e) (σ : V → List α)
    (hσ : e.IsLengthMinimal σ) : perWordSingle (evalWord σ e.lhs) ≤ p.perSingle :=
  p.perSingle_spec.2 ⟨σ, hσ, rfl⟩

end Cslib.ExponentOfPeriodicityWanted
