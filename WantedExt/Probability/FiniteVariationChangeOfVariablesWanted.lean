/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.Topology.EMetricSpace.BoundedVariation

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WantedExt.Probability

/-- **The time domain of a finite-variation path.** For $u \in [0, \infty]$, the interval $[0, u)$
of real numbers $s$ with $0 \le s < u$; it is $[0, \infty)$ when $u = \infty$. -/
def finiteVariationTimeDomain (u : ℝ≥0∞) : Set ℝ :=
  {s | 0 ≤ s ∧ ENNReal.ofReal s < u}

theorem stieltjesMeasure_isFinite_restrict_Ioc (P : StieltjesFunction ℝ) (t : ℝ) :
    IsFiniteMeasure (P.measure.restrict (Ioc 0 t)) := by
  apply isFiniteMeasure_restrict.mpr
  simp

/-- **Signed Stieltjes measure of a decomposition.** For nondecreasing right-continuous functions
$P, N : \mathbb{R} \to \mathbb{R}$ and $t \in \mathbb{R}$, the finite signed measure
$\mu_P|_{(0, t]} - \mu_N|_{(0, t]}$, where $\mu_P$ and $\mu_N$ are the Stieltjes measures of $P$
and $N$, each restricted to $(0, t]$. -/
noncomputable def finiteVariationStieltjesMeasure (P N : StieltjesFunction ℝ) (t : ℝ) :
    SignedMeasure ℝ :=
  letI : IsFiniteMeasure (P.measure.restrict (Ioc 0 t)) :=
    stieltjesMeasure_isFinite_restrict_Ioc P t
  letI : IsFiniteMeasure (N.measure.restrict (Ioc 0 t)) :=
    stieltjesMeasure_isFinite_restrict_Ioc N t
  (P.measure.restrict (Ioc 0 t)).toSignedMeasure -
    (N.measure.restrict (Ioc 0 t)).toSignedMeasure

/-- Change of variables for a right-continuous real function of locally bounded variation
on `[0, u)` and a `C¹` function. For each `t ∈ [0, u)`, genuine left limits exist on `(0, t]`.
For some Stieltjes functions `P` and `N` with `P - N = A` on `[0, t]`, let `μ` be the signed
measure `P.measure - N.measure` on `(0, t]`, with each measure restricted before conversion.
Then `s ↦ F' (A (s⁻))` is `μ`-integrable on `(0, t]`, the jump terms
`F (A s) - F (A (s⁻)) - F' (A (s⁻)) * (A s - A (s⁻))` over `s ∈ (0, t]` are summable, and
`F (A t) - F (A 0) = ∫_{(0, t]} F' (A (s⁻)) dμ(s) +
∑_{s ∈ (0, t]} (F (A s) - F (A (s⁻)) - F' (A (s⁻)) * (A s - A (s⁻)))`,
where `A (s⁻) = Function.leftLim A s`.

`A : ℝ → ℝ` represents a function on `[0, u)`; values outside that domain are immaterial.
The measures are restricted before conversion to signed measures, so no global finiteness
is required. The sum is the unconditional sum indexed by all times in `(0, t]`, with zero
terms at times without a jump. Both the integral and sum exclude zero and include `t`.

Source: A. Eberle, *Stochastic Analysis*, University of Bonn, version of November 1, 2019,
Section 6.1, Theorem 6.5.
https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf -/
theorem_wanted finiteVariation_changeOfVariables (u : ℝ≥0∞) (hu : 0 < u)
    (A F : ℝ → ℝ)
    (hA : LocallyBoundedVariationOn A (finiteVariationTimeDomain u))
    (hRight : ∀ s ∈ finiteVariationTimeDomain u, ContinuousWithinAt A (Ici s) s)
    (hF : ContDiff ℝ 1 F) :
    ∀ t ∈ finiteVariationTimeDomain u,
      (∀ s ∈ Ioc 0 t, Tendsto A (𝓝[<] s) (𝓝 (Function.leftLim A s))) ∧
      ∃ P N : StieltjesFunction ℝ,
        EqOn (fun s => P s - N s) A (Icc 0 t) ∧
        let μ := finiteVariationStieltjesMeasure P N t
        let jump : Ioc (0 : ℝ) t → ℝ := fun s =>
          F (A s) - F (Function.leftLim A s) -
            deriv F (Function.leftLim A s) * (A s - Function.leftLim A s)
        μ.IntegrableOn (fun s => deriv F (Function.leftLim A s)) (Ioc 0 t) ∧
        Summable jump ∧
        F (A t) - F (A 0) =
          (∫ᵛ s in Ioc 0 t, deriv F (Function.leftLim A s) ∂<•μ) + ∑' s, jump s

end WantedExt.Probability
