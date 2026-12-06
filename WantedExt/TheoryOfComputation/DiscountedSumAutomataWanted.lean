/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.EReal.Basic

/-! # Discounted-sum automata with multiple discount factors -/

@[expose] public section

namespace Cslib.Automata.DiscountedSumAutomataWanted

/-- Transitions of a nondeterministic automaton, including their labels. -/
def Transition {Q Symbol : Type*} (A : NA Q Symbol) :=
  {t : Q × Symbol × Q // A.Tr t.1 t.2.1 t.2.2}

/-- A nondeterministic discounted-sum automaton with multiple discount factors. -/
structure NMDA (Q Symbol : Type*) extends NA Q Symbol where
  finite_states : Finite Q
  finite_alphabet : Finite Symbol
  weight : Transition toNA → ℚ
  discount : Transition toNA → ℚ
  one_lt_discount : ∀ t, 1 < discount t

/-- A run on a finite word, with one more state than letters. -/
structure FiniteRun {Q Symbol : Type*} (A : NMDA Q Symbol) (w : List Symbol) where
  state : Fin (w.length + 1) → Q
  initial : state 0 ∈ A.start
  trans : ∀ i : Fin w.length, A.Tr (state i.castSucc) (w.get i) (state i.succ)

/-- The transition at a position of a finite run. -/
def FiniteRun.transition {Q Symbol : Type*} {A : NMDA Q Symbol} {w : List Symbol}
    (r : FiniteRun A w) (i : Fin w.length) : Transition A.toNA :=
  ⟨(r.state i.castSucc, w.get i, r.state i.succ), r.trans i⟩

/-- A run on an infinite word uses the underlying automaton's run relation. -/
structure InfiniteRun {Q Symbol : Type*} (A : NMDA Q Symbol) (w : ℕ → Symbol) where
  state : ℕ → Q
  valid : A.toNA.Run w state

/-- The transition at a position of an infinite run. -/
def InfiniteRun.transition {Q Symbol : Type*} {A : NMDA Q Symbol} {w : ℕ → Symbol}
    (r : InfiniteRun A w) (i : ℕ) : Transition A.toNA :=
  ⟨(r.state i, w i, r.state (i + 1)), r.valid.trans i⟩

/-- A finite-run weight multiplied by the inverse discounts strictly before it. -/
noncomputable def finiteTerm {Q Symbol : Type*} {A : NMDA Q Symbol} {w : List Symbol}
    (r : FiniteRun A w) (i : Fin w.length) : ℝ :=
  (A.weight (r.transition i) : ℝ) *
    ∏ j : Fin i.val,
      (A.discount (r.transition ⟨j.val, lt_trans j.isLt i.isLt⟩) : ℝ)⁻¹

/-- A finite run's value, including value zero for a run on the empty word. -/
noncomputable def finiteRunValue {Q Symbol : Type*} {A : NMDA Q Symbol} {w : List Symbol}
    (r : FiniteRun A w) : ℝ :=
  ∑ i : Fin w.length, finiteTerm r i

/-- An infinite-run weight multiplied by the inverse discounts strictly before it. -/
noncomputable def infiniteTerm {Q Symbol : Type*} {A : NMDA Q Symbol} {w : ℕ → Symbol}
    (r : InfiniteRun A w) (i : ℕ) : ℝ :=
  (A.weight (r.transition i) : ℝ) *
    ∏ j ∈ Finset.range i, (A.discount (r.transition j) : ℝ)⁻¹

/-- Real infinite-run values together with their convergent-series semantics. -/
structure RunSemantics {Q Symbol : Type*} (A : NMDA Q Symbol) where
  infiniteRunValue : ∀ (w : ℕ → Symbol), InfiniteRun A w → ℝ
  infiniteRun_hasSum : ∀ (w : ℕ → Symbol) (r : InfiniteRun A w),
    HasSum (infiniteTerm r) (infiniteRunValue w r)

/-- Integral NMDAs have integer discount factors on every transition. -/
def IsIntegral {Q Symbol : Type*} (A : NMDA Q Symbol) : Prop :=
  ∀ t : Transition A.toNA, ∃ z : ℤ, A.discount t = (z : ℚ)

/-- Deterministic NMDAs have one initial state and at most one successor per letter. -/
def IsDeterministic {Q Symbol : Type*} (A : NMDA Q Symbol) : Prop :=
  (∃ q : Q, A.start = {q}) ∧ A.toLTS.Deterministic

/-- A classical λ-NDA is an NMDA whose discounts all equal the same rational λ > 1. -/
def IsLambdaNDA {Q Symbol : Type*} (A : NMDA Q Symbol) (lam : ℚ) : Prop :=
  1 < lam ∧ ∀ t : Transition A.toNA, A.discount t = lam

/-- The two word domains are kept separate in comparison problems. -/
inductive WordKind where
  | finite
  | infinite

/-- Finite comparison words are nonempty lists (Σ⁺); infinite words are natural-indexed
sequences. -/
def Word (Symbol : Type*) : WordKind → Type _
  | .finite => {w : List Symbol // w ≠ []}
  | .infinite => ℕ → Symbol

/-- The infimum of run values, in the extended reals. The empty infimum is +∞. -/
noncomputable def wordValue {Q Symbol : Type*} {A : NMDA Q Symbol} (V : RunSemantics A)
    (kind : WordKind) : Word Symbol kind → EReal :=
  match kind with
  | .finite => fun w =>
      sInf (Set.range fun r : FiniteRun A w.val => (finiteRunValue r : EReal))
  | .infinite => fun w =>
      sInf (Set.range fun r : InfiniteRun A w => (V.infiniteRunValue w r : EReal))

/-- Non-strict containment is pointwise comparison on nonempty finite words (Σ⁺) or
infinite words, according to the selected kind. -/
def NonStrictContainment {Q R Symbol : Type*} {A : NMDA Q Symbol} {B : NMDA R Symbol}
    (V : RunSemantics A) (W : RunSemantics B) (kind : WordKind) : Prop :=
  ∀ w : Word Symbol kind, wordValue V kind w ≤ wordValue W kind w

/-- Strict containment requires strict comparison on every nonempty finite word (Σ⁺) or
infinite word, according to the selected kind. -/
def StrictContainment {Q R Symbol : Type*} {A : NMDA Q Symbol} {B : NMDA R Symbol}
    (V : RunSemantics A) (W : RunSemantics B) (kind : WordKind) : Prop :=
  ∀ w : Word Symbol kind, wordValue V kind w < wordValue W kind w

/-- Equivalence is equality of values on every nonempty finite word (Σ⁺) or infinite word,
according to the selected kind. -/
def Equivalent {Q R Symbol : Type*} {A : NMDA Q Symbol} {B : NMDA R Symbol}
    (V : RunSemantics A) (W : RunSemantics B) (kind : WordKind) : Prop :=
  ∀ w : Word Symbol kind, wordValue V kind w = wordValue W kind w

/-- **Discounted-sum automata with multiple discount factors.** Provide the real-valued
run semantics of every finite-state, finite-alphabet `NMDA`. Finite runs have value
`finiteRunValue`; infinite runs satisfy `RunSemantics.infiniteRun_hasSum` for the same
prefix-product formula. Finitely many transitions, rational weights, and discounts
strictly greater than one ensure convergence. `wordValue` takes the infimum over all
runs. `IsIntegral`, `IsDeterministic`, and `IsLambdaNDA` give the integral, deterministic,
and constant-discount refinements; `NonStrictContainment`, `StrictContainment`, and
`Equivalent` compare automata over the same `WordKind`. As in the source's finite-word
comparison problems, their finite domain is Σ⁺, the nonempty words; finite runs on the
empty list remain defined and have value zero.

Definition 1 leaves words with no runs unspecified. Here the infimum is taken in
`EReal`, with empty infimum +∞; this is an explicit extension of the real-valued
semantics on words having runs. No acceptance or transition-totality condition is imposed.

Source: Udi Boker and Guy Hefetz, "On the Comparison of Discounted-Sum Automata with
Multiple Discount Factors", FoSSaCS 2023, LNCS 13992, pp. 371–391,
doi:10.1007/978-3-031-30829-1_18; arXiv:2301.04086v2, Section 2, Definition 1,
and the comparison problems of Section 3. -/
def_wanted discounted_sum_automata {Q Symbol : Type*} (A : NMDA Q Symbol) : RunSemantics A

end Cslib.Automata.DiscountedSumAutomataWanted
