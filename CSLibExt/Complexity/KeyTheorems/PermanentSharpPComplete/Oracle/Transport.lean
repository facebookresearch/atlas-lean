/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity

/-!
# Polynomial time from a machine on raw bit strings

A polynomial-time machine on raw bit strings that sends the canonical encoding of every `a` to the
canonical encoding of `f a` is itself a polynomial-time machine for `f` in the canonical
encodings: only the encoding maps in its type change.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-- **Polynomial time from a machine on raw bit strings.** Let $\alpha$ and $\beta$ be types with
canonical bitstring encodings, $f : \alpha \to \beta$, and $F$ a function on bit lists computed in
polynomial time by a multi-stack Turing machine whose input and output encodings are the identity.
If $F$ sends the encoding of every $a \in \alpha$ to the encoding of $f(a)$, then $f$ is
polynomial-time computable for the canonical encodings. -/
theorem isPolyTime_of_raw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (f : α → β) (F : List Bool → List Bool)
    (h : Turing.TM2ComputableInPolyTime (fun l : List Bool => l) (fun l : List Bool => l) F)
    (hF : ∀ a, F (bitEncode a) = bitEncode (f a)) : IsPolyTime f := by
  refine ⟨{ h with outputsFun := fun a => ?_ }⟩
  have h' := h.outputsFun (bitEncode a)
  simp only [hF] at h'
  exact h'

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle
