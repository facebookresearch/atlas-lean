/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.CompartmentKinetics.Absorption.Model
public import Domains.Biology.Biophysics.Absorption.AUC
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Neighborhoods

/-!
# Bi-exponential and alpha-function synaptic conductance kernels

For distinct positive rise and decay time constants, the two-stage synaptic
conductance filter has a unique closed-form bi-exponential impulse response with
an exact peak time; the confluent equal-time-constant limit is the alpha-function
kernel.
-/

@[expose] public section

open Filter Topology

namespace WantedExt.Biology.SynapticKernel

/-- The synaptic filter input `u(t) = (A / τr) * exp (-t / τr)`, the solution of
`τr * u' = -u` with `u(0) = A / τr`. Defined for all real inputs; the intended
domain is `A > 0`, `τr > 0` and `t ≥ 0`. -/
noncomputable def synInput (A τr t : ℝ) : ℝ :=
  (A / τr) * Real.exp (-t / τr)

/-- The bi-exponential synaptic conductance kernel
`g(t) = A / (τd - τr) * (exp (-t / τd) - exp (-t / τr))` for distinct rise and
decay time constants. Defined for all real inputs (with `x / 0 = 0` it is `0`
when `τr = τd`); the intended domain is `A > 0`, `τr > 0`, `τd > 0`,
`τr ≠ τd` and `t ≥ 0`. -/
noncomputable def biexpKernel (A τr τd t : ℝ) : ℝ :=
  A / (τd - τr) * (Real.exp (-t / τd) - Real.exp (-t / τr))

/-- The alpha-function synaptic conductance kernel
`gα(t) = A / τ ^ 2 * t * exp (-t / τ)`. Defined for all real inputs; the
intended domain is `A > 0`, `τ > 0` and `t ≥ 0`. -/
noncomputable def alphaKernel (A τ t : ℝ) : ℝ :=
  A / τ ^ 2 * t * Real.exp (-t / τ)

/-- The bi-exponential peak time
`t_peak = τr * τd / (τd - τr) * log (τd / τr)`. Defined for all real inputs
(with `log 0 = 0` and `x / 0 = 0`); the intended domain is `τr > 0`, `τd > 0`
with `τr ≠ τd`, where it is strictly positive. -/
noncomputable def biexpPeak (τr τd : ℝ) : ℝ :=
  τr * τd / (τd - τr) * Real.log (τd / τr)

/-- **Bi-exponential and alpha-function synaptic conductance kernels.** Let `τr > 0`
and `τd > 0` be rise and decay time constants and `A > 0`. For the causal linear
second-order synaptic filter `τr * u' = -u`, `u(0) = A / τr`, `τd * g' = -g + u`,
`g(0) = 0` on `[0, ∞)`: if `τr ≠ τd` the unique solution is the bi-exponential
kernel `biexpKernel`, strictly positive on `(0, ∞)`, with total charge `A` and
unique global maximum at `biexpPeak`; the confluent limit and the direct solution
at `τr = τd = τ` is the alpha function `alphaKernel`, with total charge `A` and
unique maximum `A / (e * τ)` at `τ`.

Sources: P. Dayan and L. F. Abbott, *Theoretical Neuroscience*, MIT Press, 2001,
Ch. 5, §5.8, Eqs. (5.34)–(5.37)
(https://mitpress.mit.edu/9780262541855/theoretical-neuroscience/); G. B. Ermentrout
and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010,
Ch. 7, §7.1 (https://doi.org/10.1007/978-0-387-87708-2). -/
theorem_wanted synaptic_biexponential_alpha :
  (∀ (τr τd A : ℝ) (hτr : 0 < τr) (hτd : 0 < τd) (hA : 0 < A) (hne : τr ≠ τd),
    (∀ t : ℝ, biexpKernel A τr τd t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmount
        1 (A / τd) (1 / τr) (1 / τd) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (synInput A τr) (-(synInput A τr t) / τr) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (biexpKernel A τr τd) ((-(biexpKernel A τr τd t) + synInput A τr t) / τd) t) ∧
    (synInput A τr 0 = A / τr) ∧
    (biexpKernel A τr τd 0 = 0) ∧
    (∀ (u g : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / τr) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / τd) t) →
      u 0 = A / τr → g 0 = 0 →
      ∀ t : ℝ, 0 ≤ t → g t = biexpKernel A τr τd t) ∧
    (∀ t : ℝ, 0 < t → 0 < biexpKernel A τr τd t) ∧
    MeasureTheory.IntegrableOn (biexpKernel A τr τd) (Set.Ici 0) ∧
    (∫ t in Set.Ici 0, biexpKernel A τr τd t = A) ∧
    (0 < biexpPeak τr τd) ∧
    (∀ t : ℝ, 0 < t → biexpKernel A τr τd t ≤ biexpKernel A τr τd (biexpPeak τr τd)) ∧
    (∀ t : ℝ, 0 < t →
      biexpKernel A τr τd t = biexpKernel A τr τd (biexpPeak τr τd) → t = biexpPeak τr τd)) ∧
  (∀ (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ),
    (∀ t : ℝ, alphaKernel A τ t =
      MathlibExt.Biology.Biophysics.CompartmentKinetics.Absorption.Model.centralAmountEqual
        1 (A / τ) (1 / τ) t) ∧
    (∀ t : ℝ, 0 ≤ t → HasDerivAt (synInput A τ) (-(synInput A τ t) / τ) t) ∧
    (∀ t : ℝ, 0 ≤ t →
      HasDerivAt (alphaKernel A τ) ((-(alphaKernel A τ t) + synInput A τ t) / τ) t) ∧
    (synInput A τ 0 = A / τ) ∧
    (alphaKernel A τ 0 = 0) ∧
    (∀ (u g : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → HasDerivAt u (-(u t) / τ) t) →
      (∀ t : ℝ, 0 ≤ t → HasDerivAt g ((-(g t) + u t) / τ) t) →
      u 0 = A / τ → g 0 = 0 →
      ∀ t : ℝ, 0 ≤ t → g t = alphaKernel A τ t) ∧
    MeasureTheory.IntegrableOn (alphaKernel A τ) (Set.Ici 0) ∧
    (∫ t in Set.Ici 0, alphaKernel A τ t = A) ∧
    (alphaKernel A τ τ = A / (Real.exp 1 * τ)) ∧
    (∀ t : ℝ, 0 ≤ t → alphaKernel A τ t ≤ alphaKernel A τ τ) ∧
    (∀ t : ℝ, 0 ≤ t → alphaKernel A τ t = alphaKernel A τ τ → t = τ) ∧
    (∀ t : ℝ, 0 ≤ t →
      Filter.Tendsto (fun s => biexpKernel A s τ t) (nhdsWithin τ {s | s ≠ τ})
        (nhds (alphaKernel A τ t))))

end WantedExt.Biology.SynapticKernel
