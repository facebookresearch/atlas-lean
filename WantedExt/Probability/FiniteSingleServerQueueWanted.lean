/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.Cadlag
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import MathlibExt.Probability.Process.PoissonProcess

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WantedExt.Probability.FiniteSingleServerQueue

@[expose] public def upwardRate (finiteSource : Bool) (M : ℕ) (arrivalRate : ℝ≥0)
    (n : Fin (M + 1)) : ℝ :=
  if n.val < M then (if finiteSource then ((M - n.val : ℕ) : ℝ) else 1) * arrivalRate else 0

@[expose] public def downwardRate (M : ℕ) (serviceRate : ℝ≥0) (n : Fin (M + 1)) : ℝ :=
  if 0 < n.val then serviceRate else 0

@[expose] public def generator (finiteSource : Bool) (M : ℕ) (arrivalRate serviceRate : ℝ≥0) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  fun n m =>
    if n = m then -(upwardRate finiteSource M arrivalRate n + downwardRate M serviceRate n)
    else if n.val + 1 = m.val then upwardRate finiteSource M arrivalRate n
    else if m.val + 1 = n.val then downwardRate M serviceRate n else 0

@[expose] public noncomputable def elapsed {Ω : Type*} (M : ℕ)
    (X : ℝ≥0 → Ω → Fin (M + 1)) (g : Fin (M + 1) → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0 :=
  Real.toNNReal (∫ s in (0 : ℝ)..(t : ℝ), g (X (Real.toNNReal s) ω))

@[expose] public noncomputable def arrivalCount {Ω : Type*} (finiteSource : Bool) (M : ℕ)
    (A : ℝ≥0 → Ω → ℕ) (X : ℝ≥0 → Ω → Fin (M + 1)) (t : ℝ≥0) (ω : Ω) : ℕ :=
  if finiteSource then A (elapsed M X (fun n => ((M - n.val : ℕ) : ℝ)) t ω) ω
  else ∑ k ∈ Finset.range (A t ω),
    if ((fun s => X s ω).leftLim (PoissonProcess.hittingTime A (k + 1) ω)).val < M
    then 1 else 0

/-- **Finite single-server queue occupancy from two prescribed Poisson clocks.**

For `finiteSource = false`, `M = K` is total capacity, including the customer in service.
Independent rate-`λ` Poisson arrival attempts are accepted precisely when the state just
before the attempt is below `K`; rejected attempts are lost without retry. The independent
rate-`μ` service clock runs on busy time. Thus the upward rate is `λ` below capacity and zero
at capacity, and the downward rate is `μ` when nonempty and zero when empty.

For `finiteSource = true`, `M = N` is the number of machines. The state counts down machines,
including the machine being repaired. The failure clock runs on accumulated working-machine
time, giving upward rate `(N - n)λ`; one repairer gives downward rate `μ` above zero. The
source's working-machine index is `i = N - n`: failure decreases `i` at rate `iλ`, and repair
increases `i` at rate `μ`. Only neighboring states have nonzero off-diagonal rates, and each
diagonal is minus the total exit rate.

The returned subtype includes the rate-matrix condition, joint measurability, almost-sure
càdlàg paths, the CTMC transition law against every event in the full natural past, the
specified initial state, and the clock balance equation. The transition matrix is
`exp (t Q)`. Positive rates and almost-sure càdlàg Poisson clocks specify the usual
exponential-clock models; any initial state is allowed.

Source: R. C. Larson and A. R. Odoni,
[*Urban Operations Research*, §4.6.3, figure 4.8](https://web.mit.edu/urban_or_book/www/book/chapter4/4.6.3.html),
for total capacity and loss without retry.

Source: I. Glaropoulos, *M/M/m systems with limited number of customers*, exercise 6.6 and
figure 1, pp. 1–2 (KTH, 2012), as cited for the finite-source rates in
`ProbabilityTheory.finiteSourceRateMatrix`. These references are for the queue models, not the
construction from the two prescribed clocks. -/
public def_wanted finiteSingleServerQueueModels {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (finiteSource : Bool) (M : ℕ)
    (arrivalRate serviceRate : ℝ≥0) (hArrivalRate : 0 < arrivalRate)
    (hServiceRate : 0 < serviceRate) (n₀ : Fin (M + 1))
    (A D : ℝ≥0 → Ω → ℕ) (hA : IsPoissonProcess A arrivalRate P)
    (hD : IsPoissonProcess D serviceRate P)
    (hind : IndepFun (fun ω t => A t ω) (fun ω t => D t ω) P)
    (hAc : ∀ᵐ ω ∂P, IsCadlag fun t => A t ω)
    (hDc : ∀ᵐ ω ∂P, IsCadlag fun t => D t ω) :
    {X : ℝ≥0 → Ω → Fin (M + 1) //
      IsRateMatrix (generator finiteSource M arrivalRate serviceRate) ∧
      Measurable (Function.uncurry X) ∧
      (∀ᵐ ω ∂P, IsCadlag fun t => X t ω) ∧
      (∀ (s t : ℝ≥0) (j : Fin (M + 1)) (E : Set Ω),
        MeasurableSet[MeasurableSpace.comap
          (fun ω (u : Set.Iic s) => X u ω) inferInstance] E →
        P.real (E ∩ {ω | X (s + t) ω = j}) =
          ∫ ω in E, NormedSpace.exp
            ((t : ℝ) • generator finiteSource M arrivalRate serviceRate) (X s ω) j ∂P) ∧
      ∀ᵐ ω ∂P, X 0 ω = n₀ ∧ ∀ t : ℝ≥0,
        (X t ω).val + D (elapsed M X (fun n => if 0 < n.val then 1 else 0) t ω) ω =
          n₀.val + arrivalCount finiteSource M A X t ω}

end WantedExt.Probability.FiniteSingleServerQueue
