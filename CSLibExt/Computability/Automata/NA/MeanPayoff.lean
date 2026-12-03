/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Foundations.Semantics.LTS.Total
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator
import CSLibExt.Computability.CookLevin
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

open MathlibExt.Analysis.FunctionalAnalysis.CesaroOperator (cesaroMean)

namespace Cslib.Automata.MeanPayoff

variable {q a : Nat}

/-- A weighted automaton has `q+1` states, a designated initial state and `a` letters.
Each state–letter–state triple either has one rational weight or is absent; each
state–letter pair has a successor. With no letters, totality is vacuous. -/
structure Automaton (q a : Nat) where
  /-- The initial state. -/
  initial : Fin (q + 1)
  /-- The weight of an existing edge, or `none` for a missing edge. -/
  weight : Fin (q + 1) → Fin a → Fin (q + 1) → Option ℚ
  /-- Each state and letter admit some outgoing edge. -/
  total : ∀ s l, ∃ t : Fin (q + 1), (weight s l t).isSome = true

/-- The unweighted control has start set `{A.initial}` and a transition from `s` to `t` on `l`
exactly when `A.weight s l t` is present. -/
def Automaton.toNA (A : Automaton q a) : NA (Fin (q + 1)) (Fin a) where
  start := {A.initial}
  Tr s l t := (A.weight s l t).isSome = true

/-- A run on `w` is a state sequence `ss` with `ss 0 = A.initial` and a present weight
at `(ss i, w i, ss (i+1))` for every `i`. -/
abbrev Automaton.Run (A : Automaton q a) (w : Nat → Fin a) :=
  {ss : Nat → Fin (q + 1) // A.toNA.Run w ss}

/-- Total transitions give an infinite run on every infinite word. -/
theorem Automaton.run_nonempty (A : Automaton q a) (w : Nat → Fin a) : Nonempty (A.Run w) := by
  obtain ⟨ss, htr, hstart⟩ := Cslib.LTS.Total.omegaExecution_exists
    (lts := A.toNA.toLTS) (h := ⟨A.total⟩) A.initial w
  exact ⟨⟨ss, ⟨hstart, htr⟩⟩⟩

/-- Deterministic control makes the run over a fixed word unique. -/
theorem Automaton.run_unique (A : Automaton q a) (h : A.toNA.toLTS.Deterministic) (w : Nat → Fin a)
    (r s : A.Run w) : r = s := by
  apply Subtype.ext
  funext i
  induction i with
  | zero => exact r.property.start.trans s.property.start.symm
  | succ i ih =>
    have hs : A.toNA.Tr (s.val i) (w i) (s.val (i + 1)) := s.property.trans i
    rw [← ih] at hs
    exact Cslib.LTS.Deterministic.eq_of_tr (h := h) (r.property.trans i) hs

/-- At index `i`, the run weight is `A.weight (r.val i) (w i) (r.val (i+1))` coerced to `ℝ`.
The edge exists by the run condition, so the optional lookup does not use its default. -/
def Automaton.Run.weights {A : Automaton q a} {w : Nat → Fin a} (r : A.Run w) (i : Nat) : ℝ :=
  ((A.weight (r.val i) (w i) (r.val (i + 1))).getD 0 : ℚ)

/-- Select either the limit inferior (`limInfAvg`) or the limit superior (`limSupAvg`)
of the nonempty prefix means. -/
inductive Mode where
  | limInfAvg
  | limSupAvg
  deriving DecidableEq

/-- The limit inferior or superior, in `EReal`, of `n ↦ cesaroMean v n` at infinity.
Index `n` averages the first `n+1` weights. -/
noncomputable def Mode.eval (mode : Mode) (v : Nat → ℝ) : EReal :=
  match mode with
  | .limInfAvg => Filter.liminf (fun n => ((cesaroMean v n : ℝ) : EReal)) Filter.atTop
  | .limSupAvg => Filter.limsup (fun n => ((cesaroMean v n : ℝ) : EReal)) Filter.atTop

/-- The sum of `|A.weight s l t|` over every table position `(s,l,t)`, with missing entries
contributing zero. The sum is zero when the alphabet is empty. -/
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
    (n : Nat) : -C ≤ cesaroMean v n ∧ cesaroMean v n ≤ C := by
  have hp : (0 : ℝ) < ((n : ℝ) + 1) := by positivity
  unfold cesaroMean
  constructor
  · apply (le_div_iff₀ hp).2
    calc
      -C * ((n : ℝ) + 1) = ∑ _i ∈ Finset.range (n + 1), -C := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (h i).1
  · apply (div_le_iff₀ hp).2
    calc
      _ ≤ ∑ _i ∈ Finset.range (n + 1), C := Finset.sum_le_sum fun i _ => (h i).2
      _ = C * ((n : ℝ) + 1) := by simp [mul_comm]

/-- Both interpretations of a run's mean payoff lie between the negative and
positive finite weight bound of the automaton. -/
theorem Automaton.Run.eval_bounds {A : Automaton q a} {w : Nat → Fin a} (r : A.Run w)
    (mode : Mode) : ((-A.weightBound : ℝ) : EReal) ≤ mode.eval r.weights ∧
      mode.eval r.weights ≤ (A.weightBound : EReal) := by
  have hf : ∀ n, -A.weightBound ≤ cesaroMean r.weights n ∧
      cesaroMean r.weights n ≤ A.weightBound :=
    average_bounds (fun i => abs_le.mp (abs_weight_le r i))
  let u := fun n => ((cesaroMean r.weights n : ℝ) : EReal)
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

/-- Let `C` be the sum of absolute transition weights, counting absent entries as zero.
For either limit mode and every infinite word, the supremum of run payoffs lies in `[-C, C]`. -/
theorem Automaton.score_bounds (A : Automaton q a) (mode : Mode) (w : Nat → Fin a) :
    ((-A.weightBound : ℝ) : EReal) ≤ A.score mode w ∧ A.score mode w ≤ (A.weightBound : EReal) := by
  obtain ⟨r⟩ := A.run_nonempty w
  unfold Automaton.score
  exact ⟨(r.eval_bounds mode).1.trans (le_iSup (fun s : A.Run w => mode.eval s.weights) r),
    iSup_le fun s => (s.eval_bounds mode).2⟩

/-- A quantitative language maps each infinite word to a real value. -/
abbrev QuantitativeLanguage (a : Nat) := (Nat → Fin a) → ℝ

/-- The language maps `w` to `(A.score mode w).toReal`. The score is finite, so this
is the supremum of the run payoffs as a real number. For an empty alphabet there is no word. -/
noncomputable def Automaton.language (A : Automaton q a) (mode : Mode) : QuantitativeLanguage a :=
  fun w => (A.score mode w).toReal

/-- Coercing the real language value back gives the exact run supremum. -/
theorem Automaton.coe_language (A : Automaton q a) (mode : Mode) (w : Nat → Fin a) :
    (A.language mode w : EReal) = A.score mode w := by
  obtain ⟨lo, hi⟩ := A.score_bounds mode w
  exact EReal.coe_toReal (lt_of_le_of_lt hi (EReal.coe_lt_top _)).ne
    (lt_of_lt_of_le (EReal.bot_lt_coe _) lo).ne'

/-- For deterministic control the supremum is exactly the payoff of its unique run. -/
theorem Automaton.score_deterministic (A : Automaton q a) (h : A.toNA.toLTS.Deterministic)
    (mode : Mode) (w : Nat → Fin a) (r : A.Run w) : A.score mode w = mode.eval r.weights := by
  unfold Automaton.score
  apply le_antisymm
  · apply iSup_le
    intro s
    rw [A.run_unique h w s r]
  · exact le_iSup (fun s : A.Run w => mode.eval s.weights) r

end Cslib.Automata.MeanPayoff

end

public section

namespace Cslib.Automata.MeanPayoff

variable {q a : Nat}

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

end Cslib.Automata.MeanPayoff

end

@[expose] public section

namespace Cslib.Automata.MeanPayoff

variable {a : Nat}

namespace QuantitativeLanguage

/-- Quantitative nonemptiness at or above `ν` asks for a word `w` with `ν ≤ L w`. -/
def ThresholdNonemptyAtLeast (L : QuantitativeLanguage a) (ν : ℚ) : Prop := ∃ w, (ν : ℝ) ≤ L w

/-- Quantitative universality requires every word to reach the threshold. -/
def UniversalAt (L : QuantitativeLanguage a) (ν : ℚ) : Prop := ∀ w, (ν : ℝ) ≤ L w

/-- Universality is pointwise inclusion of the constant threshold language in `L`.
Language equivalence is pointwise equality, or both inclusions by `le_antisymm_iff`. -/
theorem universalAt_iff_const_le (L : QuantitativeLanguage a) (ν : ℚ) :
    L.UniversalAt ν ↔ (fun _ => (ν : ℝ)) ≤ L := Iff.rfl

end QuantitativeLanguage

end Cslib.Automata.MeanPayoff
