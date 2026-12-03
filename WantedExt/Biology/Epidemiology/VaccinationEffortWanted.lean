/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.VaccinationEffort

/-!
# Maximal protective vaccination effort

Statement targets for Penn and Donnelly, *Optimality of Maximal-Effort Vaccination*,
Bulletin of Mathematical Biology 85 (2023), doi:10.1007/s11538-023-01179-8, Theorems 1–3.
These are terminal comparisons for the same initial data and locally effective vaccine.
They neither compare finite-time burdens nor identify a priority ordering of groups.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VaccinationEffortWanted

open Domains.Biology.Epidemiology.VaccinationEffort MeasureTheory Set

variable {ι : Type*} [Fintype ι]

/-- Theorem 1. More cumulative first vaccinations in each group at every nonnegative time
cannot increase the weighted terminal burden. No common aggregate supply bound is needed. -/
theorem_wanted burden_le_of_dominates (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (P Q : Program ι) (hP : Admissible m P) (hQ : Admissible m Q) (h : Dominates Q P) :
    burden w Q ≤ burden w P

/-- Theorem 2. Given an attained minimum and a bounded maximal effort, some minimizer uses
all cumulative effort up to the population cap. With a.e. continuous effort, a minimizer can
use the stated rate at *every* time, switching to zero at equality with the cap. -/
theorem_wanted exists_optimal_fullEffort (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (A B χ : ℝ → ℝ) (hχ : Effort A B χ) (hmin : ∃ P, Optimal m A B (burden w) P) :
    (∃ Q, Optimal m A B (burden w) Q ∧
      ∀ t ≥ 0, ∑ g, cumulative (Q.rate g) t = min (cumulative χ t) 1) ∧
    ((∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ContinuousWithinAt χ (Ici 0) t) →
      ∃ Q, Optimal m A B (burden w) Q ∧ ∀ t ≥ 0,
        ∑ g, Q.rate g t = if cumulative χ t < 1 then χ t else 0)

/-- Theorem 3, using the terminal dose vector of an attained *costed* optimum. Equation (7)
with that total in place of one describes both a finite stop and a target approached only
asymptotically. At a finite first hitting time it stays at the terminal total thereafter.
Appendix A allows infinite stopping time. In the pointwise-rate clause, the value at a finite
switch is assigned to the stopped branch; changing one time does not affect any integral. -/
theorem_wanted exists_optimal_stoppedEffort (m : Model ι) (hm : m.Valid) (w : Weights ι)
    (F : (ι → ℝ) → ℝ) (A B χ : ℝ → ℝ) (hχ : Effort A B χ) (P : Program ι)
    (hP : Optimal m A B (fun V => burden w V + F V.finalDoses) P) :
    let target := ∑ g, P.finalDoses g
    let J := fun V => burden w V + F V.finalDoses
    (∃ Q, Optimal m A B J Q ∧ Q.finalDoses = P.finalDoses ∧
      ∀ t ≥ 0, ∑ g, cumulative (Q.rate g) t = min (cumulative χ t) target) ∧
    ((∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ContinuousWithinAt χ (Ici 0) t) →
      ∃ Q, Optimal m A B J Q ∧ Q.finalDoses = P.finalDoses ∧ ∀ t ≥ 0,
        ∑ g, Q.rate g t = if cumulative χ t < target then χ t else 0)

end WantedExt.Biology.Epidemiology.VaccinationEffortWanted
