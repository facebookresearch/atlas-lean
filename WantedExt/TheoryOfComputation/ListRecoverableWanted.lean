/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ListRecovery
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option autoImplicit false

namespace Cslib.ListRecoverableWanted

open Finset

/-!
# List-recoverable codes

A code `C ⊆ Σⁿ` is `(ζ, ℓ, L)`-list recoverable when, for every family of
lists `S₁, …, Sₙ ⊆ Σ` with `|Sᵢ| ≤ ℓ`, at most `L` codewords agree with the
lists at at least `(1 - ζ) * n` coordinates. At `ζ = 0` this is zero-error
list recovery: at most `L` codewords lie in the lists at every coordinate.

The statement below pins this formulation to the library definition
`Cslib.CodingTheory.IsListRecoverable` at coordinate type `Fin n`, for which
`Fintype.card (Fin n) = n`.

## References

* Takashi Yamakawa and Mark Zhandry, *Verifiable quantum advantage without
  structure*, FOCS 2022; Journal of the ACM 71(3), 2024, Section 4.1;
  <https://arxiv.org/abs/2204.02063>.
* Venkatesan Guruswami and Atri Rudra, *Explicit codes achieving list decoding
  capacity: error-correction with optimal redundancy*, IEEE Transactions on
  Information Theory 54(1), 2008.
-/

/-- **List-recoverable codes.** Let `C` be a code of length-`n` words over an
alphabet, i.e. `C : Finset (Fin n → α)`.

* `C` is `(ζ, ℓ, L)`-list recoverable (`IsListRecoverable C ζ ℓ L`) iff for
  every family of lists `S i` with `(S i).card ≤ ℓ`, at most `L` codewords
  agree with the lists at at least `(1 - ζ) * n` coordinates.
* At error fraction `ζ = 0` (zero-error list recovery), `IsListRecoverable C 0
  ℓ L` holds iff for every such family, at most `L` codewords satisfy
  `c i ∈ S i` at every coordinate `i`.

The alphabet needs only decidable equality; finiteness is not required
for the definition, matching `IsListRecoverable`.

Sources: Takashi Yamakawa and Mark Zhandry, *Verifiable quantum advantage
without structure*, FOCS 2022; Journal of the ACM 71(3), 2024, Section 4.1,
<https://arxiv.org/abs/2204.02063>; Venkatesan Guruswami and Atri Rudra,
*Explicit codes achieving list decoding capacity: error-correction with
optimal redundancy*, IEEE Transactions on Information Theory 54(1), 2008. -/
theorem_wanted list_recoverable {α : Type*} [DecidableEq α] (n : ℕ)
    (C : Finset (Fin n → α)) (ζ : ℝ) (ℓ L : ℕ) :
    (Cslib.CodingTheory.IsListRecoverable C ζ ℓ L ↔
      ∀ S : Fin n → Finset α, (∀ i, (S i).card ≤ ℓ) →
        (C.filter fun c => (1 - ζ) * (n : ℝ) ≤
          ((univ.filter fun i => c i ∈ S i).card : ℝ)).card ≤ L) ∧
    (Cslib.CodingTheory.IsListRecoverable C 0 ℓ L ↔
      ∀ S : Fin n → Finset α, (∀ i, (S i).card ≤ ℓ) →
        (C.filter fun c => ∀ i, c i ∈ S i).card ≤ L)

end Cslib.ListRecoverableWanted
