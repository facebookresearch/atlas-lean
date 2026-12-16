/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskAt
import Mathlib.Tactic.FinCases

/-!
# Read two entries from the same original RF mask

The two mask queries share a table and scratch stacks. Keeping both Boolean
answers in finite control is enough for tests of separation or agreement.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Route a query to the first probe vertex, in stack 2.**

Source: derived here. -/
def firstMaskProbeStacks (k : Fin 14 ↪ K) : Fin 13 ↪ K :=
  (⟨![0, 1, 2, 4, 5, 7, 8, 9, 6, 10, 11, 12, 13], by decide⟩ : Fin 13 ↪ Fin 14).trans k

/-- **Route a query to the second probe vertex, in stack 3.**

Source: derived here. -/
def secondMaskProbeStacks (k : Fin 14 ↪ K) : Fin 13 ↪ K :=
  (⟨![0, 1, 3, 4, 5, 7, 8, 9, 6, 10, 11, 12, 13], by decide⟩ : Fin 13 ↪ Fin 14).trans k

/-- **Read both entries on the original mask of an oriented pair.**

Source: derived here. -/
noncomputable def stackMaskPair (k : Fin 14 ↪ K) : Program K (Bool × Bool) :=
  bind (stackMaskAt (firstMaskProbeStacks k)) fun a =>
    bind (stackMaskAt (secondMaskProbeStacks k)) fun b => pure (a, b)

/-- **Actual runtime for two probes.** The table and all physical indices are preserved.

Source: derived here. -/
theorem stackMaskPair_run (k : Fin 14 ↪ K) (S : Store K) {n : ℕ} (u v a b : Fin n)
    (raw : List Bool) (masks : List ℕ) (hraw : bitDecode (α := List ℕ) raw = some masks)
    (h0 : (S (k 0)).length = u.val) (h1 : (S (k 1)).length = v.val)
    (h2 : (S (k 2)).length = a.val) (h3 : (S (k 3)).length = b.val)
    (h4 : (S (k 4)).length = n) (h5 : (S (k 5)).length = n * n)
    (h6 : S (k 6) = raw ++ List.replicate (n * n * n) false)
    (he : ∀ i : Fin 14, 7 ≤ i.val → S (k i) = []) :
    let C := maskAtCost n (S (k 6)).length
    Works (stackMaskPair k) (C + (C + 1)) S
      (some ((audMask masks (u, v) a, audMask masks (u, v) b), S)) := by
  let P := stackMaskAt (firstMaskProbeStacks k)
  let Q := stackMaskAt (secondMaskProbeStacks k)
  have hE₁ (i : Fin 13) (hl : 5 ≤ i.val) (hn : i ≠ 8) : S (firstMaskProbeStacks k i) = [] := by
    fin_cases i <;> first
      | exact he _ (by decide)
      | exact (hn rfl).elim
      | exact (Nat.not_le_of_lt (by decide) hl).elim
  have hE₂ (i : Fin 13) (hl : 5 ≤ i.val) (hn : i ≠ 8) : S (secondMaskProbeStacks k i) = [] := by
    fin_cases i <;> first
      | exact he _ (by decide)
      | exact (hn rfl).elim
      | exact (Nat.not_le_of_lt (by decide) hl).elim
  have hp := stackMaskAt_run (firstMaskProbeStacks k) S u v a raw masks hraw h0 h1 h2 h4 h5 h6 hE₁
  have hq := stackMaskAt_run (secondMaskProbeStacks k) S u v b raw masks hraw h0 h1 h3 h4 h5 h6 hE₂
  let tail (x : Bool) := bind Q fun y => pure (x, y)
  exact bind_some (q := tail) hp
    (bind_some (q := fun y => pure (audMask masks (u, v) a, y)) hq (pure_run _ S))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
