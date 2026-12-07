/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Probabilistic.DiscreteTimeMarkovChain
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.PartrecCode

@[expose] public section

set_option autoImplicit false

namespace Cslib.ProbabilisticCounterMachinesWanted

open Cslib.Probabilistic MeasureTheory
open scoped ENNReal

def Reaches {S AP : Type*} [Countable S] (D : DTMC S AP) (s : S) (A : Set S) : Prop :=
  ∃ n : ℕ, ∃ p : D.FinitePath s n, p.states (Fin.last n) ∈ A

def Decisive {S AP : Type*} [Countable S] (D : DTMC S AP) (s : S) (A : Set S) : Prop :=
  D.pathMeasure s {ω | ∀ n : ℕ, ω.states n ∉ A ∧ Reaches D (ω.states n) A} = 0

theorem decisive_iff_ae_eventually {S AP : Type*} [Countable S]
    (D : DTMC S AP) (s : S) (A : Set S) :
    Decisive D s A ↔
      ∀ᵐ ω ∂D.pathMeasure s, ∃ n : ℕ, ω.states n ∈ A ∨ ¬ Reaches D (ω.states n) A := by
  rw [Decisive, ae_iff]
  simp only [not_exists, not_or, not_not]

abbrev Counters (d : ℕ) := Fin d → ℕ

abbrev Configuration (q d : ℕ) := Fin q × Counters d

abbrev Transition (z o : ℕ) := Fin z ⊕ Fin o

structure ZeroTest (q d : ℕ) where
  source : Fin q
  counter : Fin d
  post : Counters d
  target : Fin q

structure Ordinary (q d : ℕ) where
  source : Fin q
  pre : Counters d
  post : Counters d
  target : Fin q

/-- Natural-number coefficient data for a polynomial with a positive constant term. -/
structure PolynomialWeight (d : ℕ) where
  coefficients : MvPolynomial (Fin d) ℕ
  positiveConstant : 0 < coefficients.constantCoeff

def weightArgument (d z o : ℕ) (t : Transition z o) (m : Counters d) : ℕ :=
  Encodable.encode (t, List.ofFn m)

/-- Finite weight data; the program certificate guarantees termination and positivity
on every encoded transition/counter-vector input. -/
inductive WeightData (d z o : ℕ) where
  | static (constants : Transition z o → ℕ+)
  | polynomial (coefficients : Transition z o → PolynomialWeight d)
  | program (code : Nat.Partrec.Code)
      (returnsPositive : ∀ (t : Transition z o) (m : Counters d),
        ∃ w : ℕ, 0 < w ∧ code.eval (weightArgument d z o t m) = Part.some w)

noncomputable def WeightData.value (d z o : ℕ) (data : WeightData d z o)
    (t : Transition z o) (m : Counters d) : ℕ :=
  match data with
  | .static constants => constants t
  | .polynomial coefficients => MvPolynomial.eval m (coefficients t).coefficients
  | .program _ returnsPositive => Classical.choose (returnsPositive t m)

theorem WeightData.value_pos (d z o : ℕ) (data : WeightData d z o)
    (t : Transition z o) (m : Counters d) : 0 < data.value d z o t m := by
  cases data with
  | static constants => exact (constants t).pos
  | polynomial coefficients =>
      classical
      let p := (coefficients t).coefficients
      have hc : 0 < p.coeff 0 := (coefficients t).positiveConstant
      have hmem : (0 : Fin d →₀ ℕ) ∈ p.support :=
        MvPolynomial.mem_support_iff.mpr (Nat.ne_of_gt hc)
      have hle : p.coeff 0 ≤ MvPolynomial.eval m p := by
        rw [MvPolynomial.eval_eq]
        simpa using (Finset.single_le_sum
          (f := fun e => p.coeff e * ∏ i ∈ e.support, m i ^ e i)
          (fun e _ => Nat.zero_le _) hmem)
      exact lt_of_lt_of_le hc hle
  | program code returnsPositive => exact (Classical.choose_spec (returnsPositive t m)).1

structure Machine (q d z o : ℕ) where
  zeroTests : Fin z → ZeroTest q d
  ordinary : Fin o → Ordinary q d
  weights : WeightData d z o

noncomputable def Machine.weight (q d z o : ℕ) (M : Machine q d z o)
    (t : Transition z o) (m : Counters d) : ℕ :=
  M.weights.value d z o t m

def Enabled (q d z o : ℕ) (M : Machine q d z o)
    (t : Transition z o) (c : Configuration q d) : Prop :=
  match t with
  | .inl i => c.1 = (M.zeroTests i).source ∧ c.2 (M.zeroTests i).counter = 0
  | .inr i => c.1 = (M.ordinary i).source ∧ ∀ p, (M.ordinary i).pre p ≤ c.2 p

def successor (q d z o : ℕ) (M : Machine q d z o)
    (t : Transition z o) (c : Configuration q d) : Configuration q d :=
  match t with
  | .inl i => ((M.zeroTests i).target, fun p => c.2 p + (M.zeroTests i).post p)
  | .inr i =>
      ((M.ordinary i).target, fun p => c.2 p - (M.ordinary i).pre p + (M.ordinary i).post p)

noncomputable def totalWeight (q d z o : ℕ) (M : Machine q d z o)
    (c : Configuration q d) : ℕ := by
  classical
  exact ∑ t : Transition z o, if Enabled q d z o M t c then M.weight q d z o t c.2 else 0

noncomputable def transitionProbability (q d z o : ℕ) (M : Machine q d z o)
    (c c' : Configuration q d) : ℝ≥0∞ := by
  classical
  exact if ∃ t : Transition z o, Enabled q d z o M t c then
    ∑ t : Transition z o,
      if Enabled q d z o M t c ∧ successor q d z o M t c = c' then
        (M.weight q d z o t c.2 : ℝ≥0∞) / (totalWeight q d z o M c : ℝ≥0∞)
      else 0
    else if c' = c then 1 else 0

def AssociatedChain (q d z o : ℕ) (M : Machine q d z o) (s₀ : Configuration q d)
    (D : DTMC (Configuration q d) Empty) : Prop :=
  D.initial = s₀ ∧ D.label = (fun _ => ∅) ∧
    ∀ c c', D.transition c c' = transitionProbability q d z o M c c'

def IsStatic (q d z o : ℕ) (M : Machine q d z o) : Prop :=
  ∀ t : Transition z o, ∃ w : ℕ+, ∀ m : Counters d, M.weight q d z o t m = w

def IsNatPolynomial (q d z o : ℕ) (M : Machine q d z o) : Prop :=
  ∀ t : Transition z o, ∃ p : MvPolynomial (Fin d) ℕ,
    0 < p.constantCoeff ∧
      ∀ m : Counters d, M.weight q d z o t m = MvPolynomial.eval m p

def IsSafeOneCounter (q z o : ℕ) (M : Machine q 1 z o) : Prop :=
  ∀ i : Fin o, (M.ordinary i).pre 0 = 1 ∧ (M.ordinary i).post 0 ≤ 2

noncomputable def DecisivenessProblem (q d z o : ℕ) (M : Machine q d z o)
    (s₀ : Configuration q d) (A : Set (Configuration q d)) : Prop :=
  ∃ D : DTMC (Configuration q d) Empty, AssociatedChain q d z o M s₀ D ∧ Decisive D s₀ A

structure FiniteTargetInput where
  controls : ℕ
  counters : ℕ
  zeroTests : ℕ
  ordinary : ℕ
  machine : Machine controls counters zeroTests ordinary
  initial : Configuration controls counters
  target : List (Configuration controls counters)

noncomputable def FiniteTargetInput.answer (I : FiniteTargetInput) : Prop :=
  DecisivenessProblem I.controls I.counters I.zeroTests I.ordinary I.machine I.initial
    {c | c ∈ I.target}

/-- **The Markov chain of a probabilistic counter machine.** Finite control, counter, and
transition sets are enumerated by `Fin`; zero tests and ordinary transitions have disjoint
indices. Weights are positive computable integers, represented by constants, natural-number
polynomial coefficients, or a program certified to return a positive weight on every input.
Polynomial weights have a positive constant term and are evaluated directly at natural-number
counter values; their evaluations are positive natural numbers.

The chain on control/counter configurations uses `transitionProbability`: enabled transitions
fire in proportion to their weights, contributions to the same successor are added, and a
deadlock has a probability-one self-loop. The supplied initial configuration ensures the
state space is nonempty. Empty labels express the source's unlabeled chain.

`Decisive` uses the prerequisite path measure and zero-step-inclusive positive-transition
reachability; `decisive_iff_ae_eventually` gives its almost-sure eventual-resolution meaning.
`IsStatic` requires constant weights. `IsNatPolynomial` is the special case of the source's
polynomial weights given by polynomials with natural-number coefficients and a positive
constant term. The source (§3, after Definition 10) allows polynomials with nonnegative
coefficients and a positive constant term whose values are positive integers, a wider class
that includes `1 + n(n+1)/2`; that class is not encoded here.
`IsSafeOneCounter` requires every ordinary transition to have
`pre 0 = 1` and `post 0 ≤ 2`: it is enabled exactly when the counter is positive (at its source
control state) and changes it by −1, 0, or +1. `DecisivenessProblem` asks for decisiveness, and
`FiniteTargetInput` lists a finite target explicitly.

Source: A. Finkel, S. Haddad, and L. Ye, "About decisiveness of dynamic probabilistic models",
CONCUR 2023, LIPIcs 279, paper 14, doi:10.4230/LIPIcs.CONCUR.2023.14;
arXiv:2305.19564v1, §§2–4, Definitions 6 and 11. -/
def_wanted probabilisticCounterMachineChain (q d z o : ℕ) (M : Machine q d z o)
    (s₀ : Configuration q d) :
    {D : DTMC (Configuration q d) Empty // AssociatedChain q d z o M s₀ D}

end Cslib.ProbabilisticCounterMachinesWanted
