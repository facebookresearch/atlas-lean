/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesDefs

namespace MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : StrongInequivalenceOfIanovSchemesInstance) :
    strongInequivalenceOfIanovSchemesDec (bitEncode i) = true ↔
      WellFormed i ∧ StrongInequivalenceOfIanovSchemesFeasible i := by
  simp [strongInequivalenceOfIanovSchemesDec, bitDecode_bitEncode]

/-- The scheme that halts at once. -/
private abbrev haltS : IanovScheme := [(2, 0, 0, 0)]

/-- The scheme `x ← f₀(x); halt`. -/
private abbrev applyS : IanovScheme := [(0, 0, 0, 0), (2, 0, 0, 0)]

/-- A scheme whose first instruction is a halt, or a test jumping back to itself, stays at its
first instruction forever. -/
private theorem iterate_stuck {D : Type} (S : IanovScheme) (F : ℕ → D → D) (P : ℕ → D → Bool)
    (x : D) (h : step S F P (0, x) = (0, x)) (n : ℕ) : (step S F P)^[n] (0, x) = (0, x) :=
  Function.iterate_fixed h n

/-- The halting scheme halts with its input only. -/
private theorem haltS_halts {D : Type} (F : ℕ → D → D) (P : ℕ → D → Bool) (x v : D) :
    HaltsWith haltS F P x v ↔ v = x := by
  constructor
  · rintro ⟨n, -, hv⟩
    rw [iterate_stuck haltS F P x rfl n] at hv
    exact hv.symm
  · rintro rfl
    exact ⟨0, rfl, rfl⟩

/-- `haltS` is a scheme. -/
private theorem haltS_isScheme (nF nP : ℕ) : IsScheme nF nP haltS :=
  ⟨by simp, fun c hc => by
    obtain rfl : c = 0 := by simpa using hc
    exact Or.inr (Or.inr rfl)⟩

/-- `applyS` is a scheme when there is at least one function. -/
private theorem applyS_isScheme (nP : ℕ) : IsScheme 1 nP applyS :=
  ⟨by simp, fun c hc => by
    change c < 2 at hc
    obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
    · exact Or.inl ⟨0, by decide, rfl, by decide⟩
    · exact Or.inr (Or.inr rfl)⟩

/-- With `f₀ = succ`, `applyS` halts with `1` on input `0` while `haltS` halts with `0`. -/
private theorem halt_apply_feasible (nP : ℕ) :
    StrongInequivalenceOfIanovSchemesFeasible (1, nP, applyS, haltS) :=
  ⟨ℕ, fun _ => Nat.succ, fun _ _ => true, 0,
    Or.inl ⟨1, 0, ⟨1, rfl, rfl⟩, (haltS_halts _ _ _ _).2 rfl, by decide⟩⟩

/-- `(0, r, 0, 0)` applies `f_r` and falls through; `(1, r, j, k)` jumps to the 1-based
target `j` when `P_r` holds and to `k` otherwise; `(2, 0, 0, 0)` halts and stays put. -/
example : step [(0, 1, 0, 0)] (fun r x => x + 10 * r) (fun _ _ => true) (0, 5) = (1, 15) ∧
    step [(1, 0, 3, 1)] (fun _ x => x) (fun _ x => x == 5) (0, 5) = (2, 5) ∧
    step [(1, 0, 3, 1)] (fun _ x => x) (fun _ x => x == 5) (0, 4) = (0, 4) ∧
    step haltS (fun _ x => x) (fun _ _ => true) (0, 7) = (0, 7) := ⟨rfl, rfl, rfl, rfl⟩

/-- Applying `f₀` once differs from halting at once, and the decision problem accepts the pair.
-/
example : strongInequivalenceOfIanovSchemesDec (bitEncode ((1, 1, applyS, haltS) :
    StrongInequivalenceOfIanovSchemesInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨applyS_isScheme 1, haltS_isScheme 1 1⟩, halt_apply_feasible 1⟩

/-- Two halting schemes agree on every interpretation. -/
private theorem halt_halt_infeasible :
    ¬ StrongInequivalenceOfIanovSchemesFeasible ((1, 1, haltS, haltS) :
      StrongInequivalenceOfIanovSchemesInstance) := by
  rintro ⟨D, F, P, x, ⟨v, w, hv, hw, hne⟩ | ⟨-, hn⟩ | ⟨hn, -⟩⟩
  · exact hne (((haltS_halts F P x v).1 hv).trans ((haltS_halts F P x w).1 hw).symm)
  · exact hn ⟨x, (haltS_halts F P x x).2 rfl⟩
  · exact hn ⟨x, (haltS_halts F P x x).2 rfl⟩

/-- The decision problem rejects the well-formed pair of halting schemes. -/
example : WellFormed ((1, 1, haltS, haltS) : StrongInequivalenceOfIanovSchemesInstance) ∧
    strongInequivalenceOfIanovSchemesDec (bitEncode ((1, 1, haltS, haltS) :
      StrongInequivalenceOfIanovSchemesInstance)) = false :=
  ⟨⟨haltS_isScheme 1 1, haltS_isScheme 1 1⟩,
    by simp [strongInequivalenceOfIanovSchemesDec, bitDecode_bitEncode, halt_halt_infeasible]⟩

/-- A test with target `0` jumps to `0 - 1 = 0`, the test itself, so the first scheme never
halts while the second does: feasible, but targets must be at least `1`. -/
example : StrongInequivalenceOfIanovSchemesFeasible
      ((1, 1, [(1, 0, 0, 0)], haltS) : StrongInequivalenceOfIanovSchemesInstance) ∧
    ¬ WellFormed ((1, 1, [(1, 0, 0, 0)], haltS) : StrongInequivalenceOfIanovSchemesInstance) := by
  refine ⟨⟨Unit, fun _ x => x, fun _ _ => true, (), Or.inr (Or.inr ⟨?_, (), (haltS_halts _ _ _ _).2
    rfl⟩)⟩, fun h => ?_⟩
  · rintro ⟨v, n, hn, -⟩
    rw [iterate_stuck _ _ _ _ rfl n] at hn
    simp at hn
  · rcases h.1.2 0 (by decide) with ⟨r, -, hr, -⟩ | ⟨r, -, j, k, hr, hj, -⟩ | hr
    · simp at hr
    · simp at hr
      omega
    · simp at hr

/-- Malformed: an empty scheme, and a function index beyond the count. -/
example : ¬ WellFormed ((1, 1, [], haltS) : StrongInequivalenceOfIanovSchemesInstance) ∧
    ¬ WellFormed ((1, 1, [(0, 1, 0, 0), (2, 0, 0, 0)], haltS) :
      StrongInequivalenceOfIanovSchemesInstance) := by
  refine ⟨fun h => h.1.1 rfl, fun h => ?_⟩
  rcases h.1.2 0 (by decide) with ⟨r, hr, he, -⟩ | ⟨r, -, j, k, he, -⟩ | he
  · simp at he
    omega
  · simp at he
  · simp at he

/-- A lone continuation bit is a truncated instance encoding. -/
example : strongInequivalenceOfIanovSchemesDec [true] = false := by
  have h : bitDecode (α := StrongInequivalenceOfIanovSchemesInstance) [true] = none := rfl
  simp [strongInequivalenceOfIanovSchemesDec, h]

end MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes
