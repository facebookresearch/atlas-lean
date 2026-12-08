/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.LinearRecurrence.CompanionDynamics

@[expose] public section

open Matrix

namespace MetaMathlibExt.LinearRecurrence

/-- **Integer linear recurrences as observations of matrix dynamics.** For a recurrence `E` of
positive order `k`, a sequence `u` solves `E` if and only if `u n` is the first coordinate of
`companionMatrix E ^ n *ᵥ s`, where `s i = u i`. In zero-based indexing, the companion matrix
has a `1` in column `i + 1` of each non-last row, last row `E.coeffs`, and zeros elsewhere.
The orbit starts at `s` and evolves by multiplication by the companion matrix.

Conversely, every observation `n ↦ c ⬝ᵥ (M ^ n *ᵥ x)` of an integer `k × k` matrix satisfies
`charpolyRecurrence M`. Its characteristic polynomial is `M.charpoly`, its coefficients are
`-M.charpoly.coeff i`, and its order is `k`, hence at most `k`; minimality is not asserted.
As in Mathlib's definition of a linear recurrence, zero coefficients are allowed, so the
Cayley–Hamilton recurrence holds from `n = 0` even for singular matrices.

Sources: J. Worrell, *The Skolem Landscape*, ICALP 2023,
DOI [10.4230/LIPIcs.ICALP.2023.5](https://doi.org/10.4230/LIPIcs.ICALP.2023.5);
J. Ouaknine and J. Worrell, *Positivity Problems for Low-Order Linear Recurrence Sequences*,
SODA 2014, [arXiv:1307.2779, §2](https://arxiv.org/abs/1307.2779). -/
theorem_wanted companionMatrix_dynamics (E : _root_.LinearRecurrence ℤ) (hE : 0 < E.order) :
    (∀ u : ℕ → ℤ, E.IsSolution u ↔
      ∀ n : ℕ, u n = ((companionMatrix E ^ n) *ᵥ (fun i ↦ u i)) ⟨0, hE⟩) ∧
    (∀ (k : ℕ) (M : Matrix (Fin k) (Fin k) ℤ) (c x : Fin k → ℤ),
      (charpolyRecurrence M).order = k ∧
      (charpolyRecurrence M).charPoly = M.charpoly ∧
      (charpolyRecurrence M).IsSolution (fun n ↦ c ⬝ᵥ (M ^ n *ᵥ x)))

end MetaMathlibExt.LinearRecurrence
