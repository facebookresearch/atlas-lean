/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Set.Image

/-!
# Cook–Reckhow proof systems

A proof system presents a language as the exact range of a total polynomial-time function.
The proof and language alphabets are both finite and may differ. The empty word is an
input, so the empty language admits no such proof system.

## References

* Stephen A. Cook and Robert A. Reckhow, *The Relative Efficiency of Propositional Proof
  Systems*, Journal of Symbolic Logic 44(1) (1979), 36–50, §1, Definition 1.3, p. 37.
  https://www.cs.toronto.edu/~sacook/homepage/cook_reckhow.pdf
-/

public section

namespace Cslib.Complexity

open MetaMathlibExt (BitstringEncoding)

/-- **Cook–Reckhow proof system.** For finite alphabets $\Gamma$ and $\Sigma$ with canonical
bitstring encodings of their symbols, a proof system for $L \subseteq \Sigma^*$ is a total
function $f : \Gamma^* \to \Sigma^*$ that is polynomial-time computable in the induced
list encodings and has range exactly $L$. A word $x$ is a proof of $y$ when $f(x) = y$.
The empty word is included among the inputs, even if $\Gamma$ has no symbols.

Source: Cook and Reckhow, *The Relative Efficiency of Propositional Proof Systems*,
§1, Definition 1.3, p. 37. -/
structure CookReckhowSystem (Γ : Type) {Δ : Type} [Fintype Γ] [Fintype Δ]
    [BitstringEncoding Γ] [BitstringEncoding Δ] (L : Set (List Δ)) where
  /-- The total map from proofs to conclusions. -/
  prove : List Γ → List Δ
  /-- The map runs in polynomial time in the canonical bitstring encodings. -/
  polyTime : IsPolyTime prove
  /-- Soundness and completeness: the range of the map is exactly the language. -/
  range_eq : Set.range prove = L

namespace CookReckhowSystem

/-- **Proofs characterize membership.** In a Cook–Reckhow system for $L$, a word $y$ belongs
to $L$ exactly when some proof word is mapped to $y$. -/
theorem mem_iff_exists_proof {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    [BitstringEncoding Γ] [BitstringEncoding Δ] {L : Set (List Δ)}
    (P : CookReckhowSystem Γ L) {y : List Δ} : y ∈ L ↔ ∃ x, P.prove x = y := by
  calc
    y ∈ L ↔ y ∈ Set.range P.prove := by rw [P.range_eq]
    _ ↔ _ := Iff.rfl

end CookReckhowSystem

end Cslib.Complexity
