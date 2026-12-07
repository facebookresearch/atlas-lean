/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import Cslib.Computability.Languages.OmegaLanguage

/-!
# Realizability of specifications over infinite words

An input or output letter is a valuation, represented by the set of propositions that are true.
A specification is an arbitrary CSLib ω-language of paired valuations. In the Mealy convention
an output may depend on the current input, whereas in the earlier-input convention the first
output has no input information. Finite-state realizability uses the existing `MealyMachine`.

## References

* Roderick Bloem, Barbara Jobstmann, Nir Piterman, Amir Pnueli and Yaniv Sa’ar,
  *Synthesis of Reactive(1) Designs*, Journal of Computer and System Sciences 78(3), 911–938
  (2012), §§2.2–2.3.1 (Mealy semantics and realizability).
* Emmanuel Filiot, Naiyong Jin and Jean-François Raskin, *An Antichain Algorithm for LTL
  Realizability*, CAV 2009, LNCS 5643, 263–277, §2, “LTL Realizability and Synthesis”
  (output player moves first), <https://inria.hal.science/inria-00489952/document>.
-/

@[expose] public section

namespace Cslib.Games

open Automata

variable {I O : Type*}

/-- **Realizability of an ω-language.** For finite proposition types $I$ and $O$, a
specification $\Phi$ over $2^I \times 2^O$ is realizable if some function on nonempty input words
has all its outcomes in $\Phi$. At time $n$ (starting at zero) the outcome pairs the input at
$n$ with the function's value on the first $n+1$ inputs, including the current one. See Bloem,
Jobstmann, Piterman, Pnueli and Sa’ar, *Synthesis of Reactive(1) Designs*, §§2.2–2.3.1. -/
def OmegaRealizable [Finite I] [Finite O] (Φ : ωLanguage (Set I × Set O)) : Prop :=
  ∃ f : {xs : List (Set I) // xs ≠ []} → Set O, ∀ x : ωSequence (Set I),
    x.zip Prod.mk (fun n ↦ f ⟨x.take (n + 1), by simp [ωSequence.take_succ]⟩) ∈ Φ

/-- **Finite-state realizability of an ω-language.** For finite proposition types $I$ and $O$,
a specification $\Phi$ over $2^I \times 2^O$ is finite-state realizable if a Mealy machine on
some finite state set produces an outcome in $\Phi$ for every input word. At time $n$ it emits
the output of the transition on the current input from the state reached after the first $n$
inputs, starting in the designated initial state for $n=0$. See Bloem, Jobstmann, Piterman,
Pnueli and Sa’ar, *Synthesis of Reactive(1) Designs*, §§2.2–2.3.1. -/
def OmegaFiniteStateRealizable [Finite I] [Finite O] (Φ : ωLanguage (Set I × Set O)) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (M : MealyMachine Q (Set I) (Set O)), ∀ x : ωSequence (Set I),
    x.zip Prod.mk (fun n ↦ (M.step (M.runState M.start (x.take n)) (x n)).2) ∈ Φ

/-- **Earlier-input realizability of an ω-language.** For finite proposition types $I$ and $O$,
a specification $\Phi$ over $2^I \times 2^O$ is earlier-input realizable if some function on
finite input words has all its outcomes in $\Phi$, with output at time $n$ determined by the
first $n$ inputs only. Its first output is the value on the empty word. See Filiot, Jin and
Raskin, *An Antichain Algorithm for LTL Realizability*, §2 (Player O moves before Player I). -/
def OmegaEarlierInputRealizable [Finite I] [Finite O] (Φ : ωLanguage (Set I × Set O)) : Prop :=
  ∃ f : List (Set I) → Set O, ∀ x : ωSequence (Set I),
    x.zip Prod.mk (fun n ↦ f (x.take n)) ∈ Φ

variable [Finite I] [Finite O] {Φ : ωLanguage (Set I × Set O)}

/-- **Witness for realizability.** A strategy on nonempty prefixes that meets the specification
on every stream witnesses realizability. -/
theorem OmegaRealizable.of_strategy (f : {xs : List (Set I) // xs ≠ []} → Set O)
    (hf : ∀ x : ωSequence (Set I),
      x.zip Prod.mk (fun n ↦ f ⟨x.take (n + 1), by simp [ωSequence.take_succ]⟩) ∈ Φ) :
    OmegaRealizable Φ :=
  ⟨f, hf⟩

/-- **Witness for finite-state realizability.** A finite Mealy machine whose paired outcome
meets the specification on every input stream witnesses finite-state realizability. -/
theorem OmegaFiniteStateRealizable.of_mealy {Q : Type} [Finite Q]
    (M : MealyMachine Q (Set I) (Set O))
    (hM : ∀ x : ωSequence (Set I),
      x.zip Prod.mk (fun n ↦ (M.step (M.runState M.start (x.take n)) (x n)).2) ∈ Φ) :
    OmegaFiniteStateRealizable Φ :=
  ⟨Q, inferInstance, M, hM⟩

/-- **Shared first output with earlier inputs only.** For any earlier-input realizable
specification, a single initial valuation works for every input stream: each stream can be
paired with an output stream beginning with that valuation to meet the specification. -/
theorem OmegaEarlierInputRealizable.exists_initial_output (h : OmegaEarlierInputRealizable Φ) :
    ∃ o : Set O, ∀ x : ωSequence (Set I), ∃ y : ωSequence (Set O),
      y 0 = o ∧ x.zip Prod.mk y ∈ Φ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f [], fun x ↦ ⟨(fun n ↦ f (x.take n)), ?_, hf x⟩⟩
  rfl

/-- **Finite-state realizability implies realizability.** Read all but the last input of the
nonempty prefix to find the current state, and use the last input to choose the output. -/
theorem OmegaFiniteStateRealizable.omegaRealizable (h : OmegaFiniteStateRealizable Φ) :
    OmegaRealizable Φ := by
  obtain ⟨Q, _, M, hM⟩ := h
  apply OmegaRealizable.of_strategy
    (fun xs ↦ (M.step (M.runState M.start xs.val.dropLast) (xs.val.getLast xs.property)).2)
  intro x
  convert hM x using 2
  apply ωSequence.ext
  intro n
  simp only [ωSequence.take_succ', List.dropLast_concat, List.getLast_concat]

/-- **Earlier-input realizability implies realizability.** Drop the current input from each
nonempty prefix before evaluating the earlier-input strategy. -/
theorem OmegaEarlierInputRealizable.omegaRealizable (h : OmegaEarlierInputRealizable Φ) :
    OmegaRealizable Φ := by
  obtain ⟨f, hf⟩ := h
  apply OmegaRealizable.of_strategy (fun xs ↦ f xs.val.dropLast)
  intro x
  convert hf x using 2
  apply ωSequence.ext
  intro n
  simp only [ωSequence.take_succ', List.dropLast_concat]

end Cslib.Games
