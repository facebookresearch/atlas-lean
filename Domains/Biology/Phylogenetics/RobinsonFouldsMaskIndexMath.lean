/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsRawAudit
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackPaddedLookup

/-!
# Physical indices for the original flat audit masks

The last coordinate varies fastest in the stock `auditMaskIndex`. A verified
physical calculation of the corresponding length can use the bounded table
lookup without assigning a new mask-table layout or changing defaults.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Computability MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

/-- **The exact numeric flattening of the original mask table.**

Source: derived here. -/
theorem auditMaskIndex_value {n : ℕ} (u v w : Fin n) :
    (auditMaskIndex n ((u, v), w)).val = w.val + n * (v.val + n * u.val) := rfl

/-- **Lookup at the physical mask index uses the original decoded mask.** `payload` is not
assumed canonical. Only its decoded value being one denotes the true bit.

Source: derived here. -/
theorem maskPayload_lookup {K : Type} [DecidableEq K] (k : Fin 6 ↪ K) (S : Store K)
    {n : ℕ} (u v w : Fin n) (word : List Bool) (masks : List ℕ)
    (hw : bitDecode (α := List ℕ) word = some masks)
    (h0 : S (k 0) = word ++ List.replicate (n * n * n) false)
    (hi : (S (k 1)).length = w.val + n * (v.val + n * u.val))
    (h2 : S (k 2) = []) (h3 : S (k 3) = []) (h4 : S (k 4) = []) (h5 : S (k 5) = []) :
    ∃ payload : List Bool,
      (decodeNat payload == 1) = audMask masks (u, v) w ∧ payload.length ≤ (S (k 0)).length ∧
      Works (peekIndexedFrame k)
        (3 * (S (k 0)).length + 2 * (S (k 1)).length + 5 +
          ((S (k 1)).length + 1) * (2 * (S (k 0)).length + 7)) S
        (some ((), Function.update S (k 2) payload)) := by
  have hin : (S (k 1)).length < n * n * n := by
    rw [hi, ← auditMaskIndex_value u v w]
    exact (auditMaskIndex n ((u, v), w)).isLt
  obtain ⟨payload, h, hlen, hr⟩ :=
    peekPaddedNatTable_run k S word masks (n * n * n) hw h0 hin h2 h3 h4 h5
  refine ⟨payload, ?_, hlen, hr⟩
  rw [h, hi, ← auditMaskIndex_value u v w]
  rfl

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
