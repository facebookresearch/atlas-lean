/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
public import Domains.Biology.InverseInstantaneousCoalescenceRate
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

/-! # IICR of a stationary population with heterogeneous effective size along the genome -/

@[expose] public section

namespace WantedExt.Biology.HeterogeneousSizeIICRWanted

open MeasureTheory Set
open scoped ENNReal Topology
open Domains.Biology.PopulationGenetics.Coalescent.AncientSizeChange
open WantedExt.Biology.InverseInstantaneousCoalescenceRateWanted

/-- Mixture tail `R(t) = Σᵢ aᵢ exp(-μᵢ t)` with `μᵢ = 1/λᵢ` (taking `1/0 = 0`), for any real
weights `aᵢ`, sizes `λᵢ` and time `t`. -/
noncomputable def mixTail (K : ℕ) (a lam : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * Real.exp (-(lam i)⁻¹ * t)

/-- Mixture density numerator `D(t) = Σᵢ aᵢ μᵢ exp(-μᵢ t)` with `μᵢ = 1/λᵢ` (taking
`1/0 = 0`), for any real weights `aᵢ`, sizes `λᵢ` and time `t`. Boitard et al. (2022,
Equation 1) write this sum as the density of the pairwise coalescence time at a random locus,
for genome proportions `aᵢ` and relative effective sizes `λᵢ`.

Source: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications
for demographic inference under linked selection", Genetics 220(3) (2022), Equation 1,
https://doi.org/10.1093/genetics/iyac008. -/
noncomputable def mixDens (K : ℕ) (a lam : Fin K → ℝ) (t : ℝ) : ℝ :=
  ∑ i, a i * (lam i)⁻¹ * Real.exp (-(lam i)⁻¹ * t)

/-- Mixture density on nonnegative times, extended by zero to negative times:
$f(t) = \sum_i a_i \mu_i \exp(-\mu_i t)$ with $\mu_i = 1/\lambda_i$ (taking $1/0 = 0$) for
$t \ge 0$, a negative value of the sum being replaced by $0$, and $f(t) = 0$ for $t < 0$, as an
extended-nonnegative-valued function of any real weights $a_i$ and sizes $\lambda_i$. Boitard et al.
(2022, Equation 1) write $f$ as the density of the pairwise coalescence time at a random locus, for
genome proportions $a_i$ and relative effective sizes $\lambda_i$.

Source: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective size
across the genome: effects on the inverse instantaneous coalescence rate (IICR) and implications
for demographic inference under linked selection", Genetics 220(3) (2022), Equation 1,
https://doi.org/10.1093/genetics/iyac008. -/
noncomputable def mixDensity (K : ℕ) (a lam : Fin K → ℝ) : ℝ → ℝ≥0∞ :=
  fun t => if 0 ≤ t then ENNReal.ofReal (mixDens K a lam t) else 0

/-- For a finite family of measures $P_i$ on $\mathbb{R}$ and real weights $a_i$, this is the
measure $\sum_i \mathrm{ENNReal.ofReal}(a_i) \cdot P_i$. Negative weights contribute zero; the
weights need not sum to one. -/
noncomputable def mixLaw (K : ℕ) (a : Fin K → ℝ) (P : Fin K → Measure ℝ) : Measure ℝ :=
  ∑ i, ENNReal.ofReal (a i) • P i

/-- The inverse instantaneous coalescence rate (IICR) of the pairwise coalescence time at a
random genomic position in a stationary panmictic population whose genome splits into
finitely many classes, class `i` carrying fraction `aᵢ` of the genome and evolving with
constant relative effective size `λᵢ` (time in coalescent units). Each class has the finite
pairwise coalescence-time law at its constant size, so its coalescence time is exponential
with rate `μᵢ = 1/λᵢ` and the position-averaged time is a mixture of exponentials. On
nonnegative times, with the Equation 1 density, the IICR is the ratio of the mixture tail to
the mixture density numerator. Whenever two of the sizes differ, the IICR is strictly
increasing backward in time, equals the weight-weighted harmonic mean of the sizes at time
zero, and converges to the largest size at infinity regardless of that class's weight.

The `Nonempty (Fin K)` hypothesis supplies the standard nonemptiness tacit in the source
(the classes carry total weight one).

Sources: S. Boitard, A. Arredondo, L. Chikhi and O. Mazet, "Heterogeneity in effective
size across the genome: effects on the inverse instantaneous coalescence rate (IICR) and
implications for demographic inference under linked selection", Genetics 220(3) (2022),
Equations 1 to 4 and the sentence after Equation 2, https://doi.org/10.1093/genetics/iyac008. -/
public theorem_wanted iicr_heterogeneous_size
    (K : ℕ) (hne : Nonempty (Fin K))
    (a lam : Fin K → ℝ)
    (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = 1)
    (hlam : ∀ i, 0 < lam i)
    (P : Fin K → Measure ℝ) [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, IsPairTimeLaw (fun _ => lam i) (P i)) :
    IsProbabilityMeasure (mixLaw K a P) ∧
    (∀ t : ℝ, 0 ≤ t → survival (mixLaw K a P) t = ENNReal.ofReal (mixTail K a lam t)) ∧
    (volume.withDensity (mixDensity K a lam) = mixLaw K a P) ∧
    (∀ t : ℝ, 0 ≤ t → iicr (mixLaw K a P) (mixDensity K a lam) t =
      some (ENNReal.ofReal (mixTail K a lam t) / ENNReal.ofReal (mixDens K a lam t))) ∧
    ((∃ i j, lam i ≠ lam j) →
      StrictMonoOn (fun t => mixTail K a lam t / mixDens K a lam t) (Ici (0 : ℝ)) ∧
      mixTail K a lam 0 / mixDens K a lam 0 = (∑ i, a i / lam i)⁻¹ ∧
      Filter.Tendsto (fun t => mixTail K a lam t / mixDens K a lam t) Filter.atTop
        (𝓝 ((Finset.univ.image lam).max'
          (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr hne)))))

end WantedExt.Biology.HeterogeneousSizeIICRWanted
