/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.Factorizations.DiagonalTwoLevel

@[expose] public section

namespace MathlibExt.QuantumInformation.DiagonalUnitaryTwoLevelWanted

open Matrix

/-- A diagonal unitary in even dimension `2 * k` is the ordered product of exactly `k`
diagonal two-level unitaries. Factor `t` retains the original entries at coordinates
`2 * t` and `2 * t + 1` and acts as the identity elsewhere. The designated pairs are
disjoint, the factors commute, and the product retains every phase exactly. Identity
factors count; `k = 0` gives the empty product. In dimension `2 ^ n`, with `1 ≤ n`,
the factor count is `2 ^ (n - 1)`.

Source: A. Barenco et al., *Elementary gates for quantum computation*,
Phys. Rev. A 52 (1995), 3457–3467, Section 8, arXiv:quant-ph/9503016.
-/
public theorem_wanted diagonal_unitary_factorization (k : ℕ) (u : Fin (2 * k) → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    let F := fun t : Fin k => diagonalPairFactor u t.val
    (List.ofFn F).length = k ∧
      (∀ t, F t ∈ unitaryGroup (Fin (2 * k)) ℂ ∧
        (F t).IsTwoLevel ⟨2 * t.val, by omega⟩ ⟨2 * t.val + 1, by omega⟩) ∧
      (∀ s t : Fin k, s ≠ t →
        Disjoint ({⟨2 * s.val, by omega⟩, ⟨2 * s.val + 1, by omega⟩} :
          Finset (Fin (2 * k)))
          {⟨2 * t.val, by omega⟩, ⟨2 * t.val + 1, by omega⟩}) ∧
      (∀ s t, Commute (F s) (F t)) ∧
      (List.ofFn F).prod = diagonal u ∧
      (∀ n : ℕ, 1 ≤ n → 2 * k = 2 ^ n →
        (List.ofFn F).length = 2 ^ (n - 1))

end MathlibExt.QuantumInformation.DiagonalUnitaryTwoLevelWanted
