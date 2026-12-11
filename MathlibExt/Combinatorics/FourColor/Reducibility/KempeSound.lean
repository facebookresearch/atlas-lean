/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Chromogram
public import MathlibExt.Combinatorics.FourColor.Reducibility.ConvNet

/-!
# Soundness principles of the Kempe closure check

Three ways to show that a trace is in the Kempe co-closure of a predicate `P` (G. Gonthier's
formal proof of the four colour theorem, math-comp/fourcolor, file `chromogram.v`,
`Kempe_coclosure`): it satisfies `P`; it is a colour permutation of a trace in the co-closure;
or every chromogram it matches is also matched by a trace in the co-closure. Also the
permutation semantics of delta swaps and conversion networks.

## Main results

* `MetaMathlibExt.FourColor.kempeCoclosure_of_mem`, `kempeCoclosure_permt`,
  `kempeCoclosure_of_cover`.
* `MetaMathlibExt.FourColor.ConvNet.testBit_apply`: a network of well-formed delta swaps
  permutes bits.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

open Color EdgePerm

variable {P : Colseq → Prop} {et : Colseq}

/-- **Traces satisfying `P` are in its co-closure.** -/
theorem kempeCoclosure_of_mem (h : P et) : KempeCoclosure P et :=
  fun _ _ hQ => ⟨et, h, hQ⟩

theorem permt_inv_permt (g : EdgePerm) (et : Colseq) : permt g.inv (permt g et) = et := by
  simp [permt, List.map_map, Function.comp_def]

/-- **The co-closure is closed under colour permutations.** -/
theorem kempeCoclosure_permt (h : KempeCoclosure P et) (g : EdgePerm) :
    KempeCoclosure P (permt g et) := by
  intro Q hQ hQe
  have := (hQ _ hQe).1 g.inv
  rw [permt_inv_permt] at this
  exact h Q hQ this

/-- **Covered traces are in the co-closure**: if every chromogram matched by `et` is matched by
some trace of the co-closure, then `et` is in the co-closure. -/
theorem kempeCoclosure_of_cover
    (h : ∀ w, matchg [] et w = true → ∃ et', KempeCoclosure P et' ∧ matchg [] et' w = true) :
    KempeCoclosure P et := by
  intro Q hQ hQe
  obtain ⟨_, w, hw, hall⟩ := hQ et hQe
  obtain ⟨et', hco, hm⟩ := h w hw
  exact hco Q hQ (hall et' hm)

namespace ConvNet

/-- **Delta swap positions**: the input bit read by output bit `i` of `dswap · m s`: `i + s` when
bit `i` of `m` is set, `i - s` when bit `i - s` of `m` is set (and `s ≤ i`), `i` otherwise. -/
def swapPos (m s i : ℕ) : ℕ :=
  if m.testBit i then i + s else if s ≤ i ∧ m.testBit (i - s) then i - s else i

/-- **Well-formed delta swaps**: no bit of `m` is `s` above another, `m &&& (m <<< s) = 0`. -/
def WfSwap (m s : ℕ) : Prop := m &&& (m <<< s) = 0

theorem WfSwap.not_both {m s : ℕ} (h : WfSwap m s) {i : ℕ} (hi : s ≤ i) :
    ¬ (m.testBit i = true ∧ m.testBit (i - s) = true) := by
  intro ⟨h1, h2⟩
  have := congrArg (fun x => x.testBit i) h
  simp [Nat.testBit_and, Nat.testBit_shiftLeft, h1, h2, hi] at this

theorem testBit_dswap {m s : ℕ} (h : WfSwap m s) (x i : ℕ) :
    (dswap x m s).testBit i = x.testBit (swapPos m s i) := by
  unfold dswap swapPos
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h1 : m.testBit i
  · have h2 : ¬ (s ≤ i ∧ m.testBit (i - s) = true) := fun ⟨hs, h2⟩ => h.not_both hs ⟨h1, h2⟩
    simp only [h1, ↓reduceIte, Bool.and_true]
    by_cases hs : s ≤ i
    · have : m.testBit (i - s) = false := by simpa [hs] using h2
      simp only [hs, this, decide_true, Bool.and_false, Bool.xor_false, Nat.add_comm s i]
      cases x.testBit i <;> simp
    · simp only [hs, decide_false, Bool.false_and, Bool.xor_false, Nat.add_comm s i]
      cases x.testBit i <;> simp
  · simp only [h1, Bool.and_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : s ≤ i
    · by_cases h3 : m.testBit (i - s)
      · simp [hs, h3]
      · simp [hs, h3]
    · simp [hs]

theorem swapPos_swapPos {m s : ℕ} (h : WfSwap m s) (i : ℕ) :
    swapPos m s (swapPos m s i) = i := by
  unfold swapPos
  by_cases h1 : m.testBit i
  · have h3 : m.testBit (i + s) = false := by
      by_contra h3
      exact h.not_both (i := i + s) (by omega) ⟨by simpa using h3, by simpa using h1⟩
    simp [h1, h3]
  · by_cases h2 : s ≤ i ∧ m.testBit (i - s) = true
    · simp [h1, h2, Nat.sub_add_cancel h2.1]
    · simp [h1, h2]

/-- **Network positions**: the input bit read by output bit `i` of `apply net`. -/
def pos : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | (m, s) :: net, i => swapPos m s (pos net i)

/-- **Well-formed networks**: every delta swap is well formed. -/
def Wf (net : List (ℕ × ℕ)) : Prop := ∀ p ∈ net, WfSwap p.1 p.2

theorem testBit_apply {net : List (ℕ × ℕ)} (h : Wf net) (x i : ℕ) :
    (apply net x).testBit i = x.testBit (pos net i) := by
  induction net generalizing x with
  | nil => rfl
  | cons p net ih =>
    obtain ⟨m, s⟩ := p
    simp only [apply, pos]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      testBit_dswap (h _ List.mem_cons_self)]

theorem pos_append (a b : List (ℕ × ℕ)) (i : ℕ) : pos (a ++ b) i = pos a (pos b i) := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨m, s⟩ := p; simp [pos, ih]

theorem pos_pos_reverse {net : List (ℕ × ℕ)} (h : Wf net) (i : ℕ) :
    pos net (pos net.reverse i) = i := by
  induction net generalizing i with
  | nil => rfl
  | cons p net ih =>
    obtain ⟨m, s⟩ := p
    simp only [List.reverse_cons, pos_append, pos]
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (swapPos m s i),
      swapPos_swapPos (h _ List.mem_cons_self)]

theorem pos_reverse_pos {net : List (ℕ × ℕ)} (h : Wf net) (i : ℕ) :
    pos net.reverse (pos net i) = i := by
  have h' : Wf net.reverse := fun q hq => h q (List.mem_reverse.mp hq)
  simpa using pos_pos_reverse h' i

theorem testBit_applyInv {net : List (ℕ × ℕ)} (h : Wf net) (x i : ℕ) :
    (applyInv net x).testBit i = x.testBit (pos net.reverse i) :=
  testBit_apply (fun q hq => h q (List.mem_reverse.mp hq)) x i

/-- **Running a network backwards inverts it.** -/
theorem applyInv_apply {net : List (ℕ × ℕ)} (h : Wf net) (x : ℕ) :
    applyInv net (apply net x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_applyInv h, testBit_apply h, pos_pos_reverse h]

end ConvNet

end MetaMathlibExt.FourColor
