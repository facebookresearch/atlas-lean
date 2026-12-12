/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.StackFrames
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.DepthFirst
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools

@[expose] public section

/-! # Prefixing every pending payload with an immutable context -/

namespace Cslib.Complexity.ClosestPrefixFrames

open Cslib.Complexity.Internal
open Turing Function MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open PolynomialEncoding ClosestValidityTools
open DepthFirst (frames)

set_option autoImplicit false

/- The framed input is consumed. The immutable prefix, output, and private tapes are separate. -/
inductive K | input | context | output | acc | payload | splitTmp | copyTmp
  deriving DecidableEq

instance : Fintype K :=
  Fintype.ofList [.input, .context, .output, .acc, .payload, .splitTmp, .copyTmp]
    (by intro k; cases k <;> decide)

/- Repeated calls to the pinned frame splitter and the stack-copy kernel. -/
inductive Lab | loop | split (l : PairSplit.Lab) | copy | restore | emit | finish | good | bad
  deriving DecidableEq, Fintype

def keys : SplitKeys K := ⟨.input, .payload, .splitTmp, by decide, by decide, by decide⟩

def splitLabel : PairSplit.Lab → Lab
  | .good => .copy
  | .bad => .bad
  | l => .split l

/- Transform `frames xs` into `frames (xs.map (ctx ++ ·))`. The prefix is copied only once per
emitted child, never once per bit of a child. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .loop => .peek .input (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .split .read) (.goto fun _ => .finish)
  | .split l => mapS keys.emb splitLabel (PairSplit.prog l)
  | .copy => moveB .context .copyTmp some id .copy .restore
  | .restore => splitB .copyTmp .context .payload some id id .restore .emit
  | .emit => emitFrame .payload .acc some id .emit .loop
  | .finish => moveB .acc .output some id .finish .good
  | .good | .bad => .halt

private theorem embeds_split : Embeds keys.emb splitLabel PairSplit.prog prog := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

/- Frame transducer layout, with a preserved context and optional existing output suffix. -/
def st (x c a o p : List Bool) : K → List Bool
  | .input => x
  | .context => c
  | .acc => a
  | .output => o
  | .payload => p
  | .splitTmp | .copyTmp => []

/- Clean call convention for prefixing a word of outer frames. -/
abbrev initial (x c o : List Bool) : K → List Bool := st x c [] o []

private theorem read_one (p x c a o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (2 * p.length + 2)
      ⟨some (.split .read), v, st (delimit p ++ x) c a o []⟩
      ⟨some .copy, v', st x c a o p⟩ := by
  obtain ⟨v', hr⟩ := split_run keys splitLabel embeds_split p x
    (st (delimit p ++ x) c a o []) v rfl rfl
  have he : update (update (st (delimit p ++ x) c a o []) .input x) .payload
      (p ++ []) = st x c a o p := by
    funext k
    cases k <;> simp [st]
  exact ⟨v', he ▸ hr⟩

private theorem copy_one (p x c a o : List Bool) (v : Bool) :
    RunLe prog (2 * c.length + 2) ⟨some .copy, v, st x c a o p⟩
      ⟨some .emit, false, st x c a o (c ++ p)⟩ := by
  have hr := copy_run (M := prog) (a := K.context) (b := K.payload) (t := K.copyTmp)
    (first := .copy) (second := .restore) (next := .emit) rfl rfl
    (by decide) (by decide) (by decide) (st x c a o p) v rfl
  have he : update (st x c a o p) .payload (c ++ p) = st x c a o (c ++ p) := by
    funext k
    cases k <;> rfl
  exact he ▸ hr

private theorem emit_one (p x c a o : List Bool) :
    RunLe prog ((c ++ p).length + 1) ⟨some .emit, false, st x c a o (c ++ p)⟩
      ⟨some .loop, false, st x c ((delimit (c ++ p)).reverse ++ a) o []⟩ := by
  have hr := StackFrames.emit_word (M := prog) (a := K.payload) (b := K.acc)
    (self := .emit) (next := .loop) rfl (by decide) (st x c a o (c ++ p)) false
  have he : update (update (st x c a o (c ++ p)) .payload []) .acc
      ((delimit (c ++ p)).reverse ++ a) = st x c ((delimit (c ++ p)).reverse ++ a) o [] := by
    funext k
    cases k <;> rfl
  exact he ▸ hr

private theorem one_frame (p x c a o : List Bool) (v : Bool) :
    RunLe prog (3 * (delimit p).length + 3 * c.length + 3)
      ⟨some .loop, v, st (delimit p ++ x) c a o []⟩
      ⟨some .loop, false, st x c ((delimit (c ++ p)).reverse ++ a) o []⟩ := by
  have first : RunLe prog 1 ⟨some .loop, v, st (delimit p ++ x) c a o []⟩
      ⟨some (.split .read), true, st (delimit p ++ x) c a o []⟩ := by
    apply (Run.single ?_).le le_rfl
    cases p <;> rfl
  obtain ⟨v', hr⟩ := read_one p x c a o true
  exact (((first.trans hr).trans (copy_one p x c a o v')).trans (emit_one p x c a o)).mono
    (by rw [List.length_append, length_delimit]; omega)

private theorem scan (xs : List (List Bool)) (c a o : List Bool) (v : Bool) :
    RunLe prog (3 * (frames xs).length + (3 * c.length + 3) * xs.length + 1)
      ⟨some .loop, v, st (frames xs) c a o []⟩
      ⟨some .finish, false, st [] c ((frames (xs.map (c ++ ·))).reverse ++ a) o []⟩ := by
  induction xs generalizing a v with
  | nil => exact (Run.single rfl).le le_rfl
  | cons p xs ih =>
    have h₁ := one_frame p (frames xs) c a o v
    have h₂ := ih ((delimit (c ++ p)).reverse ++ a) false
    have hr := h₁.trans h₂
    simp only [DepthFirst.frames_cons, List.map_cons, List.reverse_append, List.append_assoc]
    exact hr.mono (by simp only [List.length_cons, List.length_append, Nat.mul_succ]; omega)

/- Every framed payload contributes exactly twice the added context length. -/
theorem prefixed_length (xs : List (List Bool)) (c : List Bool) :
    (frames (xs.map (c ++ ·))).length = (frames xs).length + 2 * c.length * xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons, DepthFirst.frames_cons, List.length_append, length_delimit,
      List.length_cons, Nat.mul_succ, ih]
    omega

private theorem finish (c a o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (a.length + 1) ⟨some .finish, v, st [] c a o []⟩
      ⟨some .good, v', initial [] c (a.reverse ++ o)⟩ := by
  obtain ⟨v', hr⟩ := move_run (M := prog) (a := K.acc) (b := K.output)
    (self := .finish) (next := .good) rfl (by decide) (st [] c a o []) v
  have he : update (update (st [] c a o []) .acc []) .output (a.reverse ++ o) =
      initial [] c (a.reverse ++ o) := by funext k; cases k <;> rfl
  exact ⟨v', he ▸ hr⟩

/- Prefix each framed payload, clear private scratch, and put the result above the old output.
The term in the context length is charged once per child. -/
theorem run (xs : List (List Bool)) (c o : List Bool) (v : Bool) :
    ∃ v', RunLe prog (4 * (frames xs).length + (5 * c.length + 3) * xs.length + 2)
      ⟨some .loop, v, initial (frames xs) c o⟩
      ⟨some .good, v', initial [] c (frames (xs.map (c ++ ·)) ++ o)⟩ := by
  have h₁ := scan xs c [] o v
  simp only [List.append_nil] at h₁
  obtain ⟨v', h₂⟩ := finish c (frames (xs.map (c ++ ·))).reverse o false
  simp only [List.reverse_reverse, List.length_reverse, prefixed_length] at h₂
  exact ⟨v', (h₁.trans h₂).mono (le_of_eq (by ring))⟩

end Cslib.Complexity.ClosestPrefixFrames
