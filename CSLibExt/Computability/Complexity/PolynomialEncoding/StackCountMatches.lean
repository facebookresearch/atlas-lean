/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackFrameMap

/-!
# Counting occurrences of a name in a framed list

Scan a list of raw canonical name words and emit one unary marker per word equal to the
read-only query. This is useful when allocating a variable's ring and numbering its local
occurrences. The scan costs depend on the encoded list length and the word comparisons,
not on the numerical value of the query.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/- Query one payload and replace it by a single mark on equality, or by the empty word. -/
noncomputable def markEqualWord (l : Fin 7 ↪ K) : Program K Unit :=
  bind (equalWord (l 1) (l 4) (l 5) (l 6)) fun eq =>
    bind (clear (l 1)) fun _ => if eq then pushWord (l 1) [true] else pure ()

/- The payload replacement, as a pure word function for the frame scan. -/
def equalityMark (q w : List Bool) : List Bool := if w = q then [true] else []

omit [DecidableEq K] in
private theorem countSlot_ne (l : Fin 7 ↪ K) {a b : Fin 7} (h : a ≠ b) : l a ≠ l b :=
  fun he => h (l.injective he)

/- The payload replacement runs in linear time in its own bit length. The query and all
scratch stacks have their original contents at exit. -/
theorem markEqualWord_run (l : Fin 7 ↪ K) (S : Store K) (h₅ : S (l 5) = []) (h₆ : S (l 6) = []) :
    Works (markEqualWord l) (4 * (S (l 1)).length + 5) S
      (some ((), update S (l 1) (equalityMark (S (l 4)) (S (l 1))))) := by
  have d : Distinct4 (l 1) (l 4) (l 5) (l 6) :=
    ⟨countSlot_ne l (by decide), countSlot_ne l (by decide), countSlot_ne l (by decide),
      countSlot_ne l (by decide), countSlot_ne l (by decide), countSlot_ne l (by decide)⟩
  let T := update S (l 1) []
  have heq := equalWord_run _ _ _ _ d S h₅ h₆
  have hcl := clear_run (l 1) S
  have hlast : Works (if decide (S (l 1) = S (l 4)) then pushWord (l 1) [true] else pure ())
      1 T (some ((), update S (l 1) (equalityMark (S (l 4)) (S (l 1))))) := by
    by_cases h : S (l 1) = S (l 4)
    · have hp := pushWord_run (l 1) [true] T
      simpa [h, equalityMark, T, update_idem] using hp
    · simpa [h, equalityMark, T] using pure_run () T
  unfold markEqualWord
  refine (bind_some heq (bind_some hcl hlast)).mono ?_
  omega

/- The four-frame workspace is slots 0–3; the query and comparison scratch are slots 4–6. -/
def matchFrameLayout (l : Fin 7 ↪ K) : Fin 4 ↪ K :=
  ⟨fun i => l ⟨i.val, by have := i.isLt; omega⟩, fun _ _ he =>
    Fin.ext (congrArg (fun i : Fin 7 => i.val) (l.injective he))⟩

/- Scan the framed words from slot 0 and count the query matches into slot 3. -/
noncomputable def countFramedMatches (l : Fin 7 ↪ K) : Program K Unit :=
  mapFrames (matchFrameLayout l) (markEqualWord l)

/- The mathematical count, regardless of the order of matching rows. -/
def numWordMatches (q : List Bool) (rows : List (List Bool)) : ℕ :=
  (rows.filter fun w => decide (w = q)).length

private theorem flatMap_marks (q : List Bool) (rows : List (List Bool)) :
    rows.flatMap (equalityMark q) = cnt true (numWordMatches q rows) := by
  induction rows with
  | nil => rfl
  | cons w rows ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : w = q
    · have he : numWordMatches q (w :: rows) = numWordMatches q rows + 1 := by
        simp [numWordMatches, h]
      rw [he]
      simp [equalityMark, h, cnt, List.replicate_succ]
    · have he : numWordMatches q (w :: rows) = numWordMatches q rows := by
        simp [numWordMatches, h]
      rw [he]
      simp [equalityMark, h]

private theorem framed_len_bound (rows : List (List Bool)) {w : List Bool} (hw : w ∈ rows) :
    w.length ≤ (rows.flatMap delimit).length := by
  induction rows with
  | nil => exact (List.not_mem_nil hw).elim
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.length_append, length_delimit]
    rcases List.mem_cons.mp hw with rfl | ht
    · omega
    · have hh := ih ht
      omega

/-- **Bounded scan counts matches in a framed stack word.**
The stack machine counts the occurrences of the read-only query with an input-relative
polynomial step bound. The query and comparison scratch are restored.

Source: derived here. -/
theorem countFramedMatches_run (l : Fin 7 ↪ K) (rows : List (List Bool)) (q : List Bool)
    (S : Store K) (N : ℕ) (h₀ : S (l 0) = rows.flatMap delimit) (hN : (S (l 0)).length ≤ N)
    (h₁ : S (l 1) = []) (h₂ : S (l 2) = []) (h₃ : S (l 3) = []) (h₄ : S (l 4) = q)
    (h₅ : S (l 5) = []) (h₆ : S (l 6) = []) :
    ∃ T, Works (countFramedMatches l) ((rows.length + 1) * (5 * N + 12)) S (some ((), T)) ∧
      T (l 0) = [] ∧ T (l 1) = [] ∧ T (l 2) = [] ∧
      T (l 3) = cnt true (numWordMatches q rows) ∧ T (l 4) = q ∧ T (l 5) = [] ∧ T (l 6) = [] ∧
      (∀ k, k ∉ Set.range (matchFrameLayout l) → T k = S k) := by
  let p := matchFrameLayout l
  let safe (T : Store K) := T (l 4) = q ∧ T (l 5) = [] ∧ T (l 6) = []
  have outside (i : Fin 7) (hi : 4 ≤ i.val) : l i ∉ Set.range p := by
    rintro ⟨j, hj⟩
    have h := congrArg (fun k : Fin 7 => k.val) (l.injective hj)
    have hj := j.isLt
    change j.val = i.val at h
    omega
  have state_safe (A T : Store K) (h : ∀ k, k ∉ Set.range p → T k = A k) : safe A → safe T := by
    rintro ⟨h₄, h₅, h₆⟩
    exact ⟨(h _ (outside 4 (by decide))).trans h₄, (h _ (outside 5 (by decide))).trans h₅,
      (h _ (outside 6 (by decide))).trans h₆⟩
  have hb (w : List Bool) (hw : w ∈ rows) (T : Store K) (hT : safe T) (ht : T (p 1) = w) :
      Works (markEqualWord l) (4 * N + 5) T (some ((), update T (p 1) (equalityMark q w))) := by
    rcases hT with ⟨h₄, h₅, h₆⟩
    have hr := markEqualWord_run l T h₅ h₆
    change T (l 1) = w at ht
    rw [h₄, ht] at hr
    refine hr.mono ?_
    have h := framed_len_bound rows hw
    rw [h₀] at hN
    omega
  have hs (w : List Bool) (_ : w ∈ rows) : (equalityMark q w).length ≤ 1 := by
    unfold equalityMark
    split <;> decide
  obtain ⟨T, hT, ht₀, ht₁, ht₂, ht₃, hframe⟩ :=
    mapFrames_run p (markEqualWord l) (equalityMark q) safe state_safe (4 * N + 5) N 1 rows hb hs
      S ⟨h₄, h₅, h₆⟩ h₀ hN h₁ h₂
  have ht : T (l 3) = cnt true (numWordMatches q rows) := by
    change T (l 3) = (rows.flatMap (equalityMark q)).reverse ++ S (l 3) at ht₃
    simpa only [h₃, flatMap_marks, List.append_nil, cnt, List.reverse_replicate] using ht₃
  have hbound : ((rows.length + 1) * (N + (4 * N + 5) + 1 + 6)) ≤
      ((rows.length + 1) * (5 * N + 12)) := by
    apply Nat.mul_le_mul_left
    omega
  obtain ⟨ht₄, ht₅, ht₆⟩ := state_safe S T hframe ⟨h₄, h₅, h₆⟩
  exact ⟨T, hT.mono hbound, ht₀, ht₁, ht₂, ht, ht₄, ht₅, ht₆, hframe⟩

end Cslib.Complexity.PolynomialEncoding.StackWords
