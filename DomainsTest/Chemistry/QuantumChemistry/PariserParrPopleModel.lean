/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.QuantumChemistry.PariserParrPopleModel

/-!
# Checks for the Pariser–Parr–Pople model

The clauses of the model's subtype are read back at a two-site example, and the
self-consistency relation is checked to be the conjunction the type spells out.
-/

namespace WantedExt.Chemistry

open scoped BigOperators

/-- Two sites, one doubly occupied orbital, with `U = 0`, `Z = 1`, `γ = 1` and `β = 1`. -/
private noncomputable def twoSite :=
  pariserParrPopleModel 2 1 (by norm_num) (fun _ => 0) (fun _ => 1)
    (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1)
    (by ext r s; simp [Matrix.transpose_apply]) (fun _ _ _ => rfl)

-- The overlap matrix is the identity.
example : twoSite.1.1 = 1 := twoSite.2.1

-- The core diagonal is `U r - Z s * γ r s` over the one other site: `0 - 1 = -1`.
example : twoSite.1.2.1 0 0 = -1 := by
  rw [twoSite.2.2.1 0]
  simp

-- Off the diagonal the core matrix is the resonance integral.
example : twoSite.1.2.1 0 1 = 1 := twoSite.2.2.2.1 0 1 (by decide)

-- The self-consistency relation includes the occupation count.
example (P C : Matrix (Fin 2) (Fin 2) ℝ) (ε : Fin 2 → ℝ) (occ : Finset (Fin 2))
    (h : twoSite.1.2.2.2 P C ε occ) : occ.card = 1 :=
  ((twoSite.2.2.2.2.2 P C ε occ).1 h).2.2.1

end WantedExt.Chemistry
