/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.EpistasisPropagation

/-!
# Tests for the first-order reaction network definitions

The generator's off-diagonal entries are the reversed rates, the empty set is a two-port module of
the network with no reactions, eliminating no metabolites leaves the rates unchanged, and the
epistasis coefficient of two effects of `1` with joint effect `3` is `1/2`.
-/

namespace DomainsTest.Biology.Dynamics.EpistasisPropagation

open WantedExt.Biology.EpistasisPropagationWanted

-- An off-diagonal entry of the generator is the reversed rate.
example (k : Fin 2 → Fin 2 → ℝ) : generator k 0 1 = k 1 0 := by
  simp [generator]

-- With no reactions, the empty set is a two-port module with ports `0` and `1`.
example : IsTwoPortModule (fun _ _ : Fin 2 => (0 : ℝ)) ∅ 0 1 :=
  ⟨by decide, by simp, by simp, by simp⟩

-- Eliminating no metabolites leaves the rates between distinct metabolites unchanged.
example (k : Fin 3 → Fin 3 → ℝ) : reducedRate k ∅ 0 1 = k 0 1 := by
  simp [reducedRate]

-- The epistasis coefficient `(3 - 1 - 1) / (2 * 1 * 1)`.
example : epistasis 1 1 3 = 1 / 2 := by
  norm_num [epistasis]

end DomainsTest.Biology.Dynamics.EpistasisPropagation
