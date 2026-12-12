/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.Physics.BinomialSurvival

/-! # Activity of an independently decaying population -/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace WantedExt.Physics.NuclearScience

/-- **Activity as the expected number of disintegrations per second.**
Let `N₀ ≥ 1` parent nuclei have measurable, mutually independent exponential lifetimes of rate
`λ > 0` on a probability space, with no new parents. Let `S(t)` count the nuclei whose lifetime
exceeds `t`, and let `n(t)` be its mean. For `t ≥ 0`, the activity `A(t) = -n'(t)` is minus the
right derivative of `n` at `t`; it is specified together with the facts that make it the
expected rate of transformations:

1. `n` has right derivative `-λ n(t)` at `t`, and, when `t > 0`, derivative `-λ n(t)`;
2. `A(t) = λ n(t)`;
3. the expected number of transformations in `(t, t + h]`, the mean of `S(t) - S(t + h)`,
   divided by `h`, tends to `A(t)` as `h` decreases to `0`.

The activity is a property of the mean survival curve, not of an individual step-shaped record
of counts, and it is not the count rate of a detector.

Source: S. J. Ling, J. Sanny and W. Moebs, *University Physics*, volume 3, OpenStax (2016),
§10.3, equation (10.17), for activity as the magnitude `-dN/dt = λN` of the decay rate of the
deterministic decay law:
https://openstax.org/books/university-physics-volume-3/pages/10-3-radioactive-decay

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.), *Nuclear Medicine
Physics: A Handbook for Teachers and Students*, IAEA (2014), §1.1.10 and §1.4, equation (1.7),
for activity as decays per unit time with SI unit the becquerel, defined as `λ N(t)` for a large
population: https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf

The sources do not prove these statements for the independent-survival model. -/
public def_wanted expected_disintegration_rate {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (N₀ : ℕ) (hN₀ : 1 ≤ N₀)
    (rate : ℝ) (hRate : 0 < rate) (T : Fin N₀ → Ω → ℝ)
    (hMeas : ∀ i, Measurable (T i)) (hIndep : iIndepFun T μ)
    (hLaw : ∀ i, HasLaw (T i) (expMeasure rate) μ) (t : ℝ) (ht : 0 ≤ t) :
    let n : ℝ → ℝ := fun s => ∫ ω, (WantedExt.Physics.survivingAtoms T s ω : ℝ) ∂μ
    {A : ℝ //
      A = -derivWithin n (Ici t) t ∧
      HasDerivWithinAt n (-(rate * n t)) (Ici t) t ∧
      (0 < t → HasDerivAt n (-(rate * n t)) t) ∧
      A = rate * n t ∧
      Tendsto (fun h : ℝ =>
          (∫ ω, ((WantedExt.Physics.survivingAtoms T t ω : ℝ) -
            (WantedExt.Physics.survivingAtoms T (t + h) ω : ℝ)) ∂μ) / h)
        (𝓝[>] 0) (𝓝 A)}

end WantedExt.Physics.NuclearScience
