/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinarySucc
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackProgram
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Frame

/-!
# Word operations in composable stack programs

A stack holds a word with its first bit at the top. These contracts bind each basic word
operation to an actual TM2 step bound, without imposing a bound on what the word may represent.
They can be combined inside loops or called with different stacks in the same program.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.BitstringEncoding
open StackProgram.Code StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- A store with one Boolean word at each stack.
abbrev Store (K : Type) := K → List Bool

-- A subprogram whose stacks all have alphabet `Bool`.
abbrev Program (K : Type) := Partial (fun _ : K => Bool)

-- Replace the source and destination words in a single postcondition.
def setTwo (S : Store K) (a b : K) (x y : List Bool) : Store K := update (update S a x) b y

private theorem setTwo_eq {S T : Store K} {a b : K} {x y : List Bool} (hab : a ≠ b)
    (ha : T a = x) (hb : T b = y) (h : ∀ k, k ≠ a → k ≠ b → T k = S k) :
    T = setTwo S a b x y := by
  funext k
  by_cases hka : k = a
  · subst k
    simpa [setTwo, hab] using ha
  by_cases hkb : k = b
  · subst k
    simpa [setTwo] using hb
  simp [setTwo, hka, hkb, h k hka hkb]

-- Prepend a fixed word. The word is fixed in the compiled statement, not read from a stack.
def pushWord (k : K) (x : List Bool) : Program K Unit :=
  atom fun ret => emitR k x (ret (some ()))

theorem pushWord_run (k : K) (x : List Bool) (S : Store K) :
    Works (pushWord k x) 1 S (some ((), update S k (x ++ S k))) := by
  intro L m pc ret hm v
  exact ⟨_, _, v, (emitR_run (hm ()) v S).le le_rfl, rfl⟩

-- Read and consume the first bit, distinguishing an empty stack from either bit.
def pop (k : K) : Program K (Option Bool) := atom fun ret =>
  .peek k (fun _ o => o.isSome) <| .branch id
    (.pop k (fun _ o => o.getD false) (.goto fun b => ret (some (some b))))
    (.goto fun _ => ret (some none))

theorem pop_run (k : K) (S : Store K) :
    Works (pop k) 1 S (some ((S k).head?, update S k (S k).tail)) := by
  intro L m pc ret hm v
  cases hs : S k with
  | nil =>
    have he : update S k [] = S := by rw [← hs, update_eq_self]
    refine ⟨some none, S, false, (Run.single ?_).le le_rfl, ?_⟩
    · rw [hm]
      simp [pop, atom, TM2.stepAux, hs]
    · simp [he]
  | cons b rest =>
    refine ⟨some (some b), update S k rest, b, (Run.single ?_).le le_rfl, ?_⟩
    · rw [hm]
      simp [pop, atom, TM2.stepAux, hs]
    · simp

-- Return whether a word is empty without consuming it.
def empty (k : K) : Program K Bool := atom fun ret =>
  .peek k (fun _ o => o.isNone) (.goto fun b => ret (some b))

theorem empty_run (k : K) (S : Store K) :
    Works (empty k) 1 S (some ((S k).isEmpty, S)) := by
  intro L m pc ret hm v
  refine ⟨some (S k).isEmpty, S, (S k).isEmpty, (Run.single ?_).le le_rfl, rfl⟩
  rw [hm]
  cases h : S k <;> simp [empty, atom, TM2.stepAux, h]

-- Clear one word, taking one step for each bit and one additional step.
def clear (k : K) : Program K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := decr k (ret (some ())) (pc ())

theorem clear_run (k : K) (S : Store K) :
    Works (clear k) ((S k).length + 1) S (some ((), update S k [])) := by
  intro L m pc ret hm v
  have hlo (xs : List Bool) (A : Store K) (h : A k = xs) (w : Bool) :
      Run m (xs.length + 1) ⟨some (pc ()), w, A⟩
        ⟨some (ret (some ())), Flag.tag false, update A k []⟩ := by
    induction xs generalizing A w with
    | nil =>
      have he : update A k [] = A := by rw [← h, update_eq_self]
      simpa only [he, List.length_nil] using decr_run_zero (hm ()) w h
    | cons b xs ih =>
      have h₁ := decr_run_pos (hm ()) w h
      have h₂ := ih (update A k xs) (update_self _ _ _) (Flag.tag true)
      simpa only [List.length_cons, update_idem, Nat.add_left_comm 1] using h₁.trans h₂
  exact ⟨_, _, Flag.tag false, (hlo (S k) S rfl v).le le_rfl, rfl⟩

/-- **Move a stack word in reverse order.**
Move a word onto another stack, reversing its bits as it is pushed.

Source: introduced here. -/
def move (a b : K) : Program K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := moveB a b some id (pc ()) (ret (some ()))

theorem move_run (a b : K) (hab : a ≠ b) (S : Store K) :
    Works (move a b) ((S a).length + 1) S
      (some ((), setTwo S a b [] ((S a).reverse ++ S b))) := by
  intro L m pc ret hm v
  obtain ⟨w, T, h, ha, hb, hk⟩ := moveB_run (a := a) (b := b) (d := some) (g := id)
    (self := pc ()) (next := ret (some ())) (hm ()) hab (S a) (S a) [] v S
      (by simp) (by simp [IsBitBlock]) rfl
  exact ⟨_, _, w, h.le le_rfl, congrArg (fun U : Store K => some ((), U))
    (setTwo_eq hab ha (by simpa using hb) hk)⟩

/-- **Write a single canonical stack frame.**
Use the canonical single-field frame, prepending its reverse onto the accumulator.

Source: introduced here. -/
def frame (a b : K) : Program K Unit where
  Lab := Unit
  start := ()
  prog pc ret _ := emitFrame a b some id (pc ()) (ret (some ()))

theorem frame_run (a b : K) (hab : a ≠ b) (S : Store K) :
    Works (frame a b) ((S a).length + 1) S
      (some ((), setTwo S a b [] ((delimit (S a)).reverse ++ S b))) := by
  intro L m pc ret hm v
  obtain ⟨T, h, ha, hb, hk⟩ := emitFrame_run (a := a) (b := b) (d := some) (g := id)
    (self := pc ()) (next := ret (some ())) (hm ()) hab id (fun _ => rfl) (S a) [] v S rfl (by simp)
  exact ⟨_, _, _, h.le le_rfl, congrArg (fun U : Store K => some ((), U))
    (setTwo_eq hab ha (by simpa using hb) hk)⟩

/-- **Copy a stack word without changing its order.**
Prepend the source word to a destination without changing its order or consuming it.

Source: introduced here. -/
def copy (a b tmp : K) : Program K Unit where
  Lab := Bool
  start := false
  prog pc ret
    | false => moveB a tmp some id (pc false) (pc true)
    | true => splitB tmp a b some id id (pc true) (ret (some ()))

theorem copy_run (a b tmp : K) (hab : a ≠ b) (hat : a ≠ tmp) (hbt : b ≠ tmp)
    (S : Store K) (ht : S tmp = []) :
    Works (copy a b tmp) (2 * (S a).length + 2) S (some ((), update S b (S a ++ S b))) := by
  intro L m pc ret hm v
  obtain ⟨T, h, hTa, hTt, hTb, hT⟩ := copyB_run (a := a) (b := b) (t := tmp)
    (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
    (first := pc false) (second := pc true) (next := ret (some ()))
    (hm false) (hm true) hab hat hbt (fun _ => rfl) (fun _ => rfl) (S a) [] v S (by simp)
    rfl (by rw [ht]; rfl)
  have he : T = update S b (S a ++ S b) := by
    funext k
    by_cases hkb : k = b
    · subst k
      simpa using hTb
    rw [update_of_ne hkb]
    by_cases hka : k = a
    · subst k
      exact hTa
    by_cases hkt : k = tmp
    · subst k
      exact hTt
    exact hT k hka hkb hkt
  exact ⟨_, _, false, h.le le_rfl, congrArg (fun U : Store K => some ((), U)) he⟩

/-- **Increment a binary word in a stack program.**
Increment a little-endian binary word in place, using an initially empty scratch stack.

Source: introduced here. -/
def bump (a tmp : K) : Program K Unit where
  Lab := Bool
  start := false
  prog pc ret
    | false => BinarySucc.carry a tmp (pc false) (pc true)
    | true => moveB tmp a some id (pc true) (ret (some ()))

theorem bump_run (a tmp : K) (hat : a ≠ tmp) (S : Store K) (ht : S tmp = []) :
    Works (bump a tmp) (2 * (S a).length + 2) S
      (some ((), update S a (BinarySucc.incBits (S a)))) := by
  intro L m pc ret hm v
  obtain ⟨w, hr⟩ := BinarySucc.run_bits (hm false) (hm true) hat S v ht
  exact ⟨_, _, w, hr, rfl⟩

end Cslib.Complexity.PolynomialEncoding.StackWords
