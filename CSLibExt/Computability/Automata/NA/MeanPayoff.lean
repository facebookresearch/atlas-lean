/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import CSLibExt.Computability.CookLevin
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Mean-payoff automata and quantitative decision problems

Each existing transition has one rational weight. A run reads one letter per
transition. Its payoff is the lower or upper limit of the averages of its
nonempty prefixes of weights. The word value is the supremum of the payoffs
of its runs. Totality and finite weights ensure this is a real number.

Source: Chatterjee, Doyen, Edelsbrunner, Henzinger and Rannou,
[*Mean-payoff automaton expressions*, §2](https://arxiv.org/abs/1006.1492v1).
This model states the decision problems as propositions; it does not decide them.
-/

@[expose] public section

open scoped BigOperators

namespace Cslib.Automata.MeanPayoff

variable {q a : Nat}

/-- A weighted automaton has `q+1` states and `a` letters. Each state–letter–state
triple has at most one weight, and each state–letter pair has a successor. -/
structure Automaton (q a : Nat) where
  /-- The initial state. -/
  initial : Fin (q + 1)
  /-- The weight of an existing edge, or `none` for a missing edge. -/
  weight : Fin (q + 1) → Fin a → Fin (q + 1) → Option ℚ
  /-- Each state and letter admit some outgoing edge. -/
  total : ∀ s l, ∃ t : Fin (q + 1), (weight s l t).isSome = true

/-- Forget weights and reuse the ordinary nondeterministic control automaton. -/
def Automaton.toNA (A : Automaton q a) : NA (Fin (q + 1)) (Fin a) where
  start := {A.initial}
  Tr s l t := (A.weight s l t).isSome = true

/-- There is exactly one successor for each pair of a state and a letter. -/
def Automaton.Deterministic (A : Automaton q a) : Prop :=
  ∀ s l, ∃! t, A.toNA.Tr s l t

/-- A state sequence that starts at the initial state and reads the entire word. -/
abbrev Automaton.Run (A : Automaton q a) (w : Nat → Fin a) :=
  {ss : Nat → Fin (q + 1) // A.toNA.Run w ss}

/-- Total transitions give an infinite run on every infinite word. -/
theorem Automaton.run_nonempty (A : Automaton q a) (w : Nat → Fin a) : Nonempty (A.Run w) := by
  classical
  let next (s : Fin (q + 1)) (l : Fin a) := Classical.choose (A.total s l)
  let s : Nat → Fin (q + 1) := Nat.rec A.initial fun i s => next s (w i)
  refine ⟨⟨s, ⟨rfl, ?_⟩⟩⟩
  exact fun i => Classical.choose_spec (A.total (s i) (w i))

/-- Deterministic control makes the run over a fixed word unique. -/
theorem Automaton.run_unique (A : Automaton q a) (h : A.Deterministic) (w : Nat → Fin a)
    (r s : A.Run w) : r = s := by
  apply Subtype.ext
  funext i
  induction i with
  | zero => exact r.property.start.trans s.property.start.symm
  | succ i ih =>
    obtain ⟨t, _, ht⟩ := h (r.val i) (w i)
    have hr := ht _ (r.property.trans i)
    have hs : A.toNA.Tr (s.val i) (w i) (s.val (i + 1)) := s.property.trans i
    rw [← ih] at hs
    exact hr.trans (ht _ hs).symm

/-- The real weight sequence of a run. The default in the optional lookup is
never used, since the run follows existing edges. -/
def Automaton.Run.weights {A : Automaton q a} {w : Nat → Fin a} (r : A.Run w) (i : Nat) : ℝ :=
  ((A.weight (r.val i) (w i) (r.val (i + 1))).getD 0 : ℚ)

/-- Index `n` averages the first `n+1` weights, so division is always by a
positive prefix length. -/
noncomputable def prefixAverage (v : Nat → ℝ) (n : Nat) : ℝ :=
  (∑ i ∈ Finset.range (n + 1), v i) / ((n + 1 : Nat) : ℝ)

/-- The two possible limit-average interpretations. -/
inductive Mode where
  | limInfAvg
  | limSupAvg
  deriving DecidableEq

/-- Take the lower or upper limit of the nonempty prefix averages, as selected
by the mode. The extended real result also applies to unbounded sequences. -/
noncomputable def Mode.eval (mode : Mode) (v : Nat → ℝ) : EReal :=
  match mode with
  | .limInfAvg => Filter.liminf (fun n => (prefixAverage v n : EReal)) Filter.atTop
  | .limSupAvg => Filter.limsup (fun n => (prefixAverage v n : EReal)) Filter.atTop

/-- The sum of the absolute entries of the finite transition table, counting
missing entries as zero. This bounds the absolute weight of any single edge. -/
noncomputable def Automaton.weightBound (A : Automaton q a) : ℝ :=
  ∑ e : Fin (q + 1) × Fin a × Fin (q + 1),
    |(((A.weight e.1 e.2.1 e.2.2).getD 0 : ℚ) : ℝ)|

private theorem abs_weight_le {A : Automaton q a} {w : Nat → Fin a} (r : A.Run w) (i : Nat) :
    |r.weights i| ≤ A.weightBound := by
  classical
  exact Finset.single_le_sum (f := fun e : Fin (q + 1) × Fin a × Fin (q + 1) =>
    |(((A.weight e.1 e.2.1 e.2.2).getD 0 : ℚ) : ℝ)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (r.val i, w i, r.val (i + 1)))

private theorem average_bounds {v : Nat → ℝ} {C : ℝ} (h : ∀ i, -C ≤ v i ∧ v i ≤ C)
    (n : Nat) : -C ≤ prefixAverage v n ∧ prefixAverage v n ≤ C := by
  have hp : (0 : ℝ) < ((n + 1 : Nat) : ℝ) := by positivity
  unfold prefixAverage
  constructor
  · apply (le_div_iff₀ hp).2
    calc
      -C * ((n + 1 : Nat) : ℝ) = ∑ _i ∈ Finset.range (n + 1), -C := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (h i).1
  · apply (div_le_iff₀ hp).2
    calc
      _ ≤ ∑ _i ∈ Finset.range (n + 1), C := Finset.sum_le_sum fun i _ => (h i).2
      _ = C * ((n + 1 : Nat) : ℝ) := by simp [mul_comm]

/-- Both interpretations of a run's mean payoff lie between the negative and
positive finite weight bound of the automaton. -/
theorem Automaton.Run.eval_bounds {A : Automaton q a} {w : Nat → Fin a} (r : A.Run w)
    (mode : Mode) : ((-A.weightBound : ℝ) : EReal) ≤ mode.eval r.weights ∧
      mode.eval r.weights ≤ (A.weightBound : EReal) := by
  have hf : ∀ n, -A.weightBound ≤ prefixAverage r.weights n ∧
      prefixAverage r.weights n ≤ A.weightBound :=
    average_bounds (fun i => abs_le.mp (abs_weight_le r i))
  let u := fun n => (prefixAverage r.weights n : EReal)
  have h₁ : ((-A.weightBound : ℝ) : EReal) ≤ Filter.liminf u Filter.atTop :=
    Filter.le_liminf_of_le (h := Filter.Eventually.of_forall fun n =>
      EReal.coe_le_coe_iff.mpr (hf n).1)
  have h₂ : Filter.limsup u Filter.atTop ≤ (A.weightBound : EReal) :=
    Filter.limsup_le_of_le (h := Filter.Eventually.of_forall fun n =>
      EReal.coe_le_coe_iff.mpr (hf n).2)
  have h₃ : Filter.liminf u Filter.atTop ≤ Filter.limsup u Filter.atTop :=
    Filter.liminf_le_limsup
  cases mode with
  | limInfAvg => exact ⟨h₁, h₃.trans h₂⟩
  | limSupAvg => exact ⟨h₁.trans h₃, h₂⟩

/-- The supremum of the chosen mean-payoff values over all runs on the word. -/
noncomputable def Automaton.score (A : Automaton q a) (mode : Mode) (w : Nat → Fin a) : EReal :=
  ⨆ r : A.Run w, mode.eval r.weights

/-- The supremum has real endpoints as bounds, using totality for the lower bound. -/
theorem Automaton.score_bounds (A : Automaton q a) (mode : Mode) (w : Nat → Fin a) :
    ((-A.weightBound : ℝ) : EReal) ≤ A.score mode w ∧ A.score mode w ≤ (A.weightBound : EReal) := by
  obtain ⟨r⟩ := A.run_nonempty w
  unfold Automaton.score
  exact ⟨(r.eval_bounds mode).1.trans (le_iSup (fun s : A.Run w => mode.eval s.weights) r),
    iSup_le fun s => (s.eval_bounds mode).2⟩

/-- A quantitative language maps each infinite word to a real value. -/
abbrev QuantitativeLanguage (a : Nat) := (Nat → Fin a) → ℝ

/-- The real-valued quantitative language of a total mean-payoff automaton. -/
noncomputable def Automaton.language (A : Automaton q a) (mode : Mode) : QuantitativeLanguage a :=
  fun w => (A.score mode w).toReal

/-- Coercing the real language value back gives the exact run supremum. -/
theorem Automaton.coe_language (A : Automaton q a) (mode : Mode) (w : Nat → Fin a) :
    (A.language mode w : EReal) = A.score mode w := by
  obtain ⟨lo, hi⟩ := A.score_bounds mode w
  exact EReal.coe_toReal (lt_of_le_of_lt hi (EReal.coe_lt_top _)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe _) lo).ne'

/-- For deterministic control the supremum is exactly the payoff of its unique run. -/
theorem Automaton.score_deterministic (A : Automaton q a) (h : A.Deterministic) (mode : Mode)
    (w : Nat → Fin a) (r : A.Run w) : A.score mode w = mode.eval r.weights := by
  unfold Automaton.score
  apply le_antisymm
  · apply iSup_le
    intro s
    rw [A.run_unique h w s r]
  · exact le_iSup (fun s : A.Run w => mode.eval s.weights) r

open Cslib.CookLevin (encodeNatPrefix) in
/-- Encode a table entry by a presence bit, and on an edge its numerator sign,
absolute numerator and positive denominator. The two magnitudes use the stock
self-delimiting binary natural code. -/
def encodeWeight : Option ℚ → List Bool
  | none => [false]
  | some r => true :: decide (r.num < 0) :: (encodeNatPrefix r.num.natAbs ++ encodeNatPrefix r.den)

open Cslib.CookLevin (encodeNatPrefix) in
/-- Encode the state count, alphabet size, initial state, and each table entry
in lexicographic order of source state, letter, and target state. -/
def Automaton.encode (A : Automaton q a) : List Bool :=
  encodeNatPrefix (q + 1) ++ encodeNatPrefix a ++ encodeNatPrefix A.initial.val ++
    (List.ofFn fun s => (List.ofFn fun l => (List.ofFn fun t =>
      encodeWeight (A.weight s l t)).flatten).flatten).flatten

namespace QuantitativeLanguage

/-- Quantitative nonemptiness asks for a word at or above the threshold. -/
def ThresholdNonempty (L : QuantitativeLanguage a) (ν : ℚ) : Prop := ∃ w, (ν : ℝ) ≤ L w

/-- Quantitative universality requires every word to reach the threshold. -/
def UniversalAt (L : QuantitativeLanguage a) (ν : ℚ) : Prop := ∀ w, (ν : ℝ) ≤ L w

/-- Quantitative inclusion of `L₁` in `L₂`: every word has a value in `L₁` at most its value
in `L₂`. -/
def Included (L₁ L₂ : QuantitativeLanguage a) : Prop := ∀ w, L₁ w ≤ L₂ w

/-- Universality is inclusion of the constant-threshold language. -/
theorem universalAt_iff_included (L : QuantitativeLanguage a) (ν : ℚ) :
    L.UniversalAt ν ↔ Included (fun _ => (ν : ℝ)) L := Iff.rfl

/-- Quantitative equivalence, expressed as equality of functions, is mutual inclusion. -/
theorem eq_iff_mutual_inclusion (L₁ L₂ : QuantitativeLanguage a) :
    L₁ = L₂ ↔ Included L₁ L₂ ∧ Included L₂ L₁ := by
  constructor
  · rintro rfl
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact funext fun w => le_antisymm (h₁ w) (h₂ w)

end QuantitativeLanguage

end Cslib.Automata.MeanPayoff
