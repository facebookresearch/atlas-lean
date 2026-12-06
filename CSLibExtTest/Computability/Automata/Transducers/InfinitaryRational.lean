/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Transducers.InfinitaryRational

/-! # Büchi transducers: erasing transitions and infinite output -/

namespace Cslib.Automata.BuchiTransducerTest

open BuchiTransducer

private def machine : BuchiTransducer Bool Bool :=
  ⟨0, [0], [(0, ([], [false]), 0), (0, ([true], [false]), 0)]⟩

private abbrev labels : ωSequence (List Bool × List Bool) :=
  .cons ([], [false]) (.const ([true], [false]))

private theorem singleton_blocks (a : Bool) (n : ℕ) :
    ((ωSequence.const [a]).take n).flatten = (ωSequence.const a).take n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ωSequence.take_succ', ih]

private theorem spells_singletons (a : Bool) :
    (ωSequence.const [a]).Spells (ωSequence.const a) := by
  constructor
  · intro n
    simp [singleton_blocks]
  · intro k
    exact ⟨k, by simp [singleton_blocks]⟩

private theorem spells_after_silence (a : Bool) :
    (ωSequence.cons [] (.const [a])).Spells (.const a) := by
  constructor
  · intro n
    cases n with
    | zero => rfl
    | succ n => simp [ωSequence.take_succ_cons, singleton_blocks]
  · intro k
    exact ⟨k + 1, by simp [ωSequence.take_succ_cons, singleton_blocks]⟩

-- A legal accepting computation has a silent first input block but never stops writing output.
example : machine.Realizes (.const true) (.const false) := by
  refine ⟨labels, ?_, ?_, ?_⟩
  · let q : ↥machine.states := ⟨0, by decide⟩
    refine ⟨ωSequence.const q, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact List.Mem.head _
      | succ i => exact List.Mem.tail _ (List.Mem.head _)
    · exact Filter.Eventually.frequently (Filter.Eventually.of_forall (fun _ => List.Mem.head _))
  · have eq : labels.map Prod.fst = ωSequence.cons [] (.const [true]) := by
      ext i
      cases i <;> rfl
    rw [eq]
    exact spells_after_silence true
  · have eq : labels.map Prod.snd = ωSequence.const [false] := by
      ext i
      cases i <;> rfl
    rw [eq]
    exact spells_singletons false

-- The other tape cannot supply missing progress, even when the empty chunks form an infinite loop.
example (x : ωSequence Bool) : ¬ (ωSequence.const ([] : List Bool)).Spells x :=
  ωSequence.not_spells_empty x

-- Every computation of this table can recur in its final state and emit input forever, but
-- the output is permanently silent. Its realized relation must be empty, not universal.
private def silentOutput : BuchiTransducer Bool Bool := ⟨0, [0], [(0, ([true], []), 0)]⟩

example (x y : ωSequence Bool) : ¬ silentOutput.Realizes x y := by
  rintro ⟨ls, ⟨ss, run, _⟩, _, hout⟩
  have he : ls.map Prod.snd = ωSequence.const ([] : List Bool) := by
    apply DFunLike.ext
    intro i
    have step := run.trans i
    change (Subtype.val (ss i), ls i, Subtype.val (ss (i + 1))) ∈
      [(0, ([true], []), 0)] at step
    have hlabel : ls i = ([true], []) := congrArg (fun e => e.2.1) (List.mem_singleton.mp step)
    exact congrArg Prod.snd hlabel
  exact ωSequence.not_spells_empty y (he ▸ hout)

-- A single input stream has two distinct realized outputs. Distinct runs alone would not
-- witness failure of functionality if they produced the same stream.
private def branching : BuchiTransducer Bool Bool :=
  ⟨0, [0], [(0, ([true], [false]), 0), (0, ([true], [true]), 0)]⟩

private theorem branching_realizes (b : Bool) : branching.Realizes (.const true) (.const b) := by
  let q : ↥branching.states := ⟨0, by decide⟩
  refine ⟨ωSequence.const ([true], [b]), ⟨ωSequence.const q, ⟨rfl, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro i
    cases b with
    | false => exact List.Mem.head _
    | true => exact List.Mem.tail _ (List.Mem.head _)
  · exact Filter.Eventually.frequently (Filter.Eventually.of_forall (fun _ => List.Mem.head _))
  · simpa only [ωSequence.map_const] using spells_singletons true
  · simpa only [ωSequence.map_const] using spells_singletons b

example : ¬ branching.Functional := by
  intro h
  have he := h (branching_realizes false) (branching_realizes true)
  have bad : false = true := congrArg (fun (w : ωSequence Bool) => w 0) he
  contradiction

end Cslib.Automata.BuchiTransducerTest
