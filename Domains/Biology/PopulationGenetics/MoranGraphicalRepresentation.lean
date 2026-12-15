/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import MathlibExt.Probability.Process.MarkedPoissonProcess

/-!
# Graphical representation of the two-type Moran model

Independent Poisson channels and their fecundity and viability interpretations.
-/

@[expose] public section

namespace WantedExt.Biology.MoranGraphicalRepresentationWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

abbrev Configuration (N : ℕ) := Fin N → Fin 2

/-- A graphical channel on `N` individuals: a neutral arrow from a tail to a tip, a selective
arrow from a tail to a tip, or a mutation mark at an individual with a destination type `0` or
`1`. Arrows from an individual to itself are included. -/
inductive Channel (N : ℕ)
  | neutral (tail tip : Fin N)
  | selective (tail tip : Fin N)
  | mutation (individual : Fin N) (type : Fin 2)
  deriving DecidableEq, Fintype

instance (N : ℕ) : MeasurableSpace (Channel N) := ⊤

abbrev EventStream (N : ℕ) := ℕ → ℝ≥0 × Channel N

/-- The rate of a channel, for population size `N`, selection rate `s`, mutation rate `u` and
mutation probabilities `ν`: `1 / (2 N)` for each neutral arrow, `s / N` for each selective arrow,
and `u ν(a)` for each mutation mark with destination type `a`. It does not depend on the type
configuration. -/
noncomputable def channelRate (N : ℕ) (s u : ℝ≥0) (ν : Fin 2 → ℝ≥0) : Channel N → ℝ≥0
  | .neutral _ _ => 1 / (2 * N)
  | .selective _ _ => s / N
  | .mutation _ a => u * ν a

/-- The effect of one channel on a configuration `x`. At a neutral arrow from `i` to `j`, the
tip `j` takes the type of the tail `i`. A selective arrow from `i` to `j` is used when its tail has
type `0` in the fecundity reading, or when its tip has type `1` in the viability reading; a used
selective arrow gives `j` the type of `i`, and an unused one changes nothing. At a mutation mark
at `i` with destination type `a`, the individual `i` takes type `a`. -/
def update (N : ℕ) (viability : Bool) (e : Channel N) (x : Configuration N) :
    Configuration N :=
  match e with
  | .neutral i j => Function.update x j (x i)
  | .selective i j =>
      if (if viability then x j = 1 else x i = 0) then Function.update x j (x i) else x
  | .mutation i a => Function.update x i a

/-- The configuration obtained from `x` by applying, in stream order, the channels of the first
`k` events of the stream, each as `update` does in the given reading. Events that change nothing
count among the `k`. -/
def stateAfter (N : ℕ) (viability : Bool) (g : EventStream N) (x : Configuration N) :
    ℕ → Configuration N
  | 0 => x
  | k + 1 => update N viability (g k).2 (stateAfter N viability g x k)

noncomputable def eventCount (N : ℕ) (g : EventStream N) (t : ℝ≥0) : ℕ :=
  {k : ℕ | (g k).1 ≤ t}.ncard

noncomputable def channelCount (N : ℕ) (g : EventStream N) (e : Channel N) (t : ℝ≥0) : ℕ :=
  {k : ℕ | (g k).1 ≤ t ∧ (g k).2 = e}.ncard

/-- The configuration at time `t` read from `x`: the channels of the first `m` events of the
stream are applied to `x` in stream order, where `m` is the number of events at times at most `t`,
and `m = 0` when there are infinitely many. For a stream with strictly increasing positive times
and finitely many events in every bounded time interval, these are exactly the events in
`(0, t]`. -/
noncomputable def readPath (N : ℕ) (viability : Bool) (g : EventStream N)
    (x : Configuration N) (t : ℝ≥0) : Configuration N :=
  stateAfter N viability g x (eventCount N g t)

/-- The rate of an individual of type `a` with selection rate `s`. In the fecundity reading it is
the reproduction rate, `1/2 + s` for type `0` and `1/2` for type `1`; in the viability reading it
is the death rate, `1/2 + s` for type `1` and `1/2` for type `0`. -/
noncomputable def individualRate (viability : Bool) (s : ℝ≥0) (a : Fin 2) : ℝ≥0 :=
  1 / 2 + if (if viability then a = 1 else a = 0) then s else 0

/-- The Moran generator applied to a function `f` of the configuration, at `x`, for population size
`N`, selection rate `s`, mutation rate `u` and mutation probabilities `ν`. For each ordered pair
`(i, j)` of individuals, `i = j` included, `j` takes the type of `i` at rate `r / N`, where `r` is
the individual rate of the type of `i` in the fecundity reading and of the type of `j` in the
viability reading; and each individual `i` takes type `a` at rate `u ν(a)`. Thus the value is
`∑ i, ∑ j, (r / N) (f (x[j ↦ x i]) - f x) + ∑ i, ∑ a, u ν(a) (f (x[i ↦ a]) - f x)`, where
`x[j ↦ b]` is `x` with the type of `j` set to `b`; a change that leaves `x` as it is contributes
zero. -/
noncomputable def moranGenerator (N : ℕ) (viability : Bool) (s u : ℝ≥0)
    (ν : Fin 2 → ℝ≥0) (f : Configuration N → ℝ) (x : Configuration N) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    (individualRate viability s (if viability then x j else x i) : ℝ) / N *
      (f (Function.update x j (x i)) - f x)) +
  ∑ i : Fin N, ∑ a : Fin 2, (u * ν a : ℝ≥0) * (f (Function.update x i a) - f x)

noncomputable def moranMatrix (N : ℕ) (viability : Bool) (s u : ℝ≥0)
    (ν : Fin 2 → ℝ≥0) : Matrix (Configuration N) (Configuration N) ℝ := by
  classical
  exact fun x y => moranGenerator N viability s u ν (fun z => if z = y then 1 else 0) x

/-- The transition matrix `exp(t Q)` at time `t` of the finite-state continuous-time Moran chain,
where `Q` is its rate matrix: `Q(x, y)` is the Moran generator, for the same reading and parameters
`N`, `s`, `u` and `ν`, applied to the indicator function of `y` and evaluated at `x`. -/
noncomputable def moranTransition (N : ℕ) (viability : Bool) (s u : ℝ≥0)
    (ν : Fin 2 → ℝ≥0) (t : ℝ≥0) : Matrix (Configuration N) (Configuration N) ℝ := by
  classical
  exact NormedSpace.exp ((t : ℝ) • moranMatrix N viability s u ν)

private def channelEquiv (N : ℕ) : Channel N ≃
    (Fin N × Fin N) ⊕ ((Fin N × Fin N) ⊕ (Fin N × Fin 2)) where
  toFun
    | .neutral i j => Sum.inl (i, j)
    | .selective i j => Sum.inr (Sum.inl (i, j))
    | .mutation i a => Sum.inr (Sum.inr (i, a))
  invFun
    | Sum.inl (i, j) => .neutral i j
    | Sum.inr (Sum.inl (i, j)) => .selective i j
    | Sum.inr (Sum.inr (i, a)) => .mutation i a
  left_inv e := by cases e <;> rfl
  right_inv e := by rcases e with e | e <;> rcases e with _ | _ <;> rfl

private theorem totalRate_channelRate (N : ℕ) (hN : 1 ≤ N) (s u : ℝ≥0)
    (ν : Fin 2 → ℝ≥0) (hν_sum : ν 0 + ν 1 = 1) :
    ProbabilityTheory.MarkedPoissonProcess.totalRate (channelRate N s u ν) =
      (N : ℝ≥0) / 2 + N * s + N * u := by
  have hN0 : (N : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < N))
  rw [ProbabilityTheory.MarkedPoissonProcess.totalRate, Fintype.sum_equiv (channelEquiv N)
    (channelRate N s u ν) (fun e => channelRate N s u ν ((channelEquiv N).symm e))
    (fun x => by rw [Equiv.symm_apply_apply])]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, channelEquiv]
  simp [channelRate]
  field_simp [hN0]
  rw [hν_sum]
  ring

private theorem mutation_channelRate_le (N : ℕ) (s u : ℝ≥0) (ν : Fin 2 → ℝ≥0)
    (hν_le : ∀ a, ν a ≤ 1) (i : Fin N) (a : Fin 2) :
    channelRate N s u ν (.mutation i a) ≤ u := by
  simp only [channelRate]
  exact mul_le_of_le_one_right (by positivity) (hν_le a)

private theorem sum_channelGenerator_eq_moranGenerator (N : ℕ) (hN : 1 ≤ N)
    (viability : Bool) (s u : ℝ≥0) (ν : Fin 2 → ℝ≥0) (f : Configuration N → ℝ)
    (x : Configuration N) :
    ∑ e : Channel N, (channelRate N s u ν e : ℝ) * (f (update N viability e x) - f x) =
      moranGenerator N viability s u ν f x := by
  have hN0 : (N : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (by omega : 0 < N))
  rw [Fintype.sum_equiv (channelEquiv N)
    (fun e => (channelRate N s u ν e : ℝ) * (f (update N viability e x) - f x))
    (fun e => (channelRate N s u ν ((channelEquiv N).symm e) : ℝ) *
      (f (update N viability ((channelEquiv N).symm e) x) - f x))
    (fun e => by rw [Equiv.symm_apply_apply])]
  cases viability <;>
    simp only [Fintype.sum_sum_type, channelEquiv, moranGenerator, individualRate,
      channelRate, update, Bool.false_eq_true, ite_false, ite_true, Fin.isValue] <;>
    simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    rw [← add_assoc] <;>
    congr 1 <;>
    rw [← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;>
    intro i hi <;>
    rw [← Finset.sum_add_distrib] <;>
    apply Finset.sum_congr rfl <;>
    intro j hj <;>
    split_ifs with h <;>
    simp [h] <;>
    field_simp [hN0] <;>
    simp

private theorem uniformizedGenerator_eq_moranMatrix (N : ℕ) (hN : 1 ≤ N)
    (viability : Bool) (s u : ℝ≥0) (ν : Fin 2 → ℝ≥0)
    (hR : 0 < ProbabilityTheory.MarkedPoissonProcess.totalRate (channelRate N s u ν)) :
    (ProbabilityTheory.MarkedPoissonProcess.totalRate (channelRate N s u ν) : ℝ) •
        (ProbabilityTheory.IteratedRandomMap.markTransition
          (ProbabilityTheory.MarkedPoissonProcess.markPMF (channelRate N s u ν) hR).toMeasure
          (fun x e => update N viability e x) - 1) =
      moranMatrix N viability s u ν := by
  ext x y
  rw [ProbabilityTheory.MarkedPoissonProcess.smul_markTransition_sub_one_apply]
  simpa only [moranMatrix] using
    sum_channelGenerator_eq_moranGenerator N hN viability s u ν
      (fun z => if z = y then 1 else 0) x

private theorem stateAfter_eq_run (N : ℕ) (viability : Bool) (g : EventStream N)
    (x : Configuration N) (k : ℕ) :
    stateAfter N viability g x k =
      ProbabilityTheory.IteratedRandomMap.run (fun z e => update N viability e z) x
        (fun l => (g l).2) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stateAfter, ProbabilityTheory.IteratedRandomMap.run_succ, ih]

/-- **Graphical representation of the two-type Moran model with selection and mutation.**
For `N ≥ 1`, nonnegative selection and mutation rates, and mutation probabilities summing to
one, there is a single untyped graphical law, independent of the initial configuration.
Its neutral, selective and mutation channels are independent Poisson processes at the rates
in `channelRate`. Almost surely the stream has strictly increasing positive times and finitely
many events in every bounded time interval, so chronological reading determines all later types.
The fecundity reading gives type-`0` reproduction rate `1/2+s` and type-`1` rate `1/2`;
the viability reading gives type-`1` death rate `1/2+s` and type-`0` rate `1/2`.
Replacement is uniform over all `N` individuals, including the parent, and each individual
mutates at rate `u` with destination probabilities `ν`.
The finite-dimensional laws below specify the resulting continuous-time Moran chain, rather
than only matching its formal generator. Local finiteness and measurability make the source's
chronological construction precise; totalized exceptional streams have zero graphical measure.

Source: E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172
(2018), 156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 2 and Figure 1;
section and figure numbering as in arXiv:1710.08209v1, pp. 3–6. -/
public theorem graphicalRepresentation (N : ℕ) (hN : 1 ≤ N) (s u : ℝ≥0)
    (ν : Fin 2 → ℝ≥0) (hν_le : ∀ a, ν a ≤ 1) (hν_sum : ν 0 + ν 1 = 1) :
    ∃ G : Measure (EventStream N), IsProbabilityMeasure G ∧
      (∀ᵐ g ∂G, 0 < (g 0).1 ∧ StrictMono (fun k => (g k).1) ∧
        ∀ t : ℝ≥0, {k : ℕ | (g k).1 ≤ t}.Finite) ∧
      iIndepFun (fun e : Channel N => fun g : EventStream N =>
        fun t : ℝ≥0 => channelCount N g e t) G ∧
      (∀ e : Channel N,
        HasIndepIncrements (fun t g => channelCount N g e t) G ∧
        ∀ a b : ℝ≥0, a ≤ b →
          HasLaw (fun g => channelCount N g e b - channelCount N g e a)
            (poissonMeasure (channelRate N s u ν e * (b - a))) G) ∧
      (∀ viability x t, Measurable (fun g => readPath N viability g x t)) ∧
      (∀ᵐ g ∂G, ∀ x : Configuration N, readPath N false g x 0 = x) ∧
      (∀ viability x (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
        ∀ y : Fin (n + 1) → Configuration N,
          G {g | ∀ i, readPath N viability g x (t i) = y i} =
            ENNReal.ofReal (moranTransition N viability s u ν (t 0) x (y 0) *
              ∏ i : Fin n,
                moranTransition N viability s u ν (t i.succ - t i.castSucc)
                  (y i.castSucc) (y i.succ))) := by
  classical
  let rate := channelRate N s u ν
  have htotal : ProbabilityTheory.MarkedPoissonProcess.totalRate rate =
      (N : ℝ≥0) / 2 + N * s + N * u := by
    simpa only [rate] using totalRate_channelRate N hN s u ν hν_sum
  have hpositive : 0 < ProbabilityTheory.MarkedPoissonProcess.totalRate rate := by
    rw [htotal]
    have hNpos : 0 < (N : ℝ≥0) := by exact_mod_cast (by omega : 0 < N)
    positivity
  have hrate_data : 0 < ProbabilityTheory.MarkedPoissonProcess.totalRate rate ∧
      ∀ i a, rate (.mutation i a) ≤ u := by
    exact ⟨hpositive, fun i a => mutation_channelRate_le N s u ν hν_le i a⟩
  let hR := hrate_data.1
  let G := ProbabilityTheory.MarkedPoissonProcess.eventStreamMeasure rate hR
  have hproc := ProbabilityTheory.MarkedPoissonProcess.eventStream_markedCount_processes rate hR
  refine ⟨G, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ProbabilityTheory.MarkedPoissonProcess.ae_eventStreamMeasure_regular rate hR
  · simpa only [G, channelCount, ProbabilityTheory.MarkedPoissonProcess.markedCount] using hproc.1
  · simpa only [G, channelCount, ProbabilityTheory.MarkedPoissonProcess.markedCount, rate]
      using hproc.2
  · intro viability x t
    have hf : Measurable fun p : Configuration N × Channel N =>
        update N viability p.2 p.1 := Measurable.of_discrete
    simpa only [readPath, eventCount, ProbabilityTheory.MarkedPoissonProcess.eventCount,
      stateAfter_eq_run] using
      ProbabilityTheory.MarkedPoissonProcess.measurable_run_eventCount
        (fun z e => update N viability e z) hf x t
  · filter_upwards
      [ProbabilityTheory.MarkedPoissonProcess.ae_eventStreamMeasure_regular rate hR] with g hg
    intro x
    have hzero : eventCount N g 0 = 0 := by
      rw [eventCount]
      have hempty : {k : ℕ | (g k).1 ≤ 0} = ∅ := by
        ext k
        constructor
        · intro hk
          exact (not_le_of_gt
            (lt_of_lt_of_le hg.1 (hg.2.1.monotone (Nat.zero_le k)))) hk
        · intro hk
          cases hk
      rw [hempty]
      simp
    simp only [readPath, hzero, stateAfter]
  · intro viability x n t ht y
    have hf : Measurable fun p : Configuration N × Channel N =>
        update N viability p.2 p.1 := Measurable.of_discrete
    have hfd := ProbabilityTheory.MarkedPoissonProcess.eventStreamMeasure_run_fdd
      rate hR (fun z e => update N viability e z) hf x t ht y
    have hgen := uniformizedGenerator_eq_moranMatrix N hN viability s u ν hR
    simpa only [G, readPath, eventCount, ProbabilityTheory.MarkedPoissonProcess.eventCount,
      stateAfter_eq_run, rate, hgen, ProbabilityTheory.ctmcTransition, moranTransition] using hfd

end WantedExt.Biology.MoranGraphicalRepresentationWanted
