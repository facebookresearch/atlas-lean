/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Compositions of `n + 1` from compositions of `n`

For `1 ≤ n`, increasing the first part of a composition of `n`, or prepending a part `1` to
it, gives each composition of `n + 1` exactly once: `extendEquiv` identifies two copies of
the compositions of `n` with the compositions of `n + 1`.
-/

namespace MetaMathlibExt.CompositionSucc

@[expose] public section

/-- Increase the first entry of a list by one; the empty list stays empty. -/
def bump : List ℕ → List ℕ
  | [] => []
  | p :: ps => (p + 1) :: ps

/-- For `1 ≤ n`, the map from two copies of the compositions of `n` to the compositions of
`n + 1` that increases the first part of a composition in the left copy and prepends a part
`1` to a composition in the right copy. -/
def extend {n : ℕ} (hn : 1 ≤ n) :
    Composition n ⊕ Composition n → Composition (n + 1)
  | .inl ⟨[], _, hs⟩ => by simp at hs; omega
  | .inl ⟨p :: ps, hp, hs⟩ =>
    ⟨(p + 1) :: ps, by
      simpa using fun i (hi : i ∈ ps) => hp (List.mem_cons_of_mem _ hi), by
      simp only [List.sum_cons] at hs ⊢
      omega⟩
  | .inr c =>
    ⟨1 :: c.blocks, by simpa using fun i (hi : i ∈ c.blocks) => c.blocks_pos hi, by
      simp [Nat.add_comm]⟩

/-- The inverse of `extend`: a composition of `n + 1` whose first part is `1` loses it and
goes to the right copy; otherwise its first part decreases by one and it goes to the left
copy. -/
def shorten {n : ℕ} : Composition (n + 1) → Composition n ⊕ Composition n
  | ⟨[], _, hs⟩ => by simp at hs
  | ⟨0 :: _, hp, _⟩ => by have := hp List.mem_cons_self; omega
  | ⟨1 :: ps, hp, hs⟩ =>
    .inr ⟨ps, fun hi => hp (List.mem_cons_of_mem _ hi), by simp only [List.sum_cons] at hs; omega⟩
  | ⟨(p + 2) :: ps, hp, hs⟩ =>
    .inl ⟨(p + 1) :: ps, by
      simpa using fun i (hi : i ∈ ps) => hp (List.mem_cons_of_mem _ hi), by
      simp only [List.sum_cons] at hs ⊢
      omega⟩

/-- For `1 ≤ n`, two copies of the compositions of `n` correspond to the compositions of
`n + 1`, by `extend` and `shorten`. -/
def extendEquiv {n : ℕ} (hn : 1 ≤ n) :
    Composition n ⊕ Composition n ≃ Composition (n + 1) where
  toFun := extend hn
  invFun := shorten
  left_inv := by
    rintro (⟨_ | ⟨_ | p, ps⟩, hp, hs⟩ | c)
    · simp at hs; omega
    · have := hp List.mem_cons_self; omega
    · rfl
    · rfl
  right_inv := by
    rintro ⟨_ | ⟨_ | _ | p, ps⟩, hp, hs⟩
    · simp at hs
    · have := hp List.mem_cons_self; omega
    · rfl
    · rfl

end

end MetaMathlibExt.CompositionSucc
