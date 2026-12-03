/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vaccination effort and terminal burden

M. J. Penn and C. A. Donnelly, *Optimality of Maximal-Effort Vaccination*, Bulletin of
Mathematical Biology 85 (2023), doi:10.1007/s11538-023-01179-8, §§2–4 and Appendix A.
The control is the rate of first vaccinations in each group. Groups, initial conditions and
vaccine benefits are fixed when comparing policies. The endpoint counts removals according
to vaccination status **when infected**, not status at removal. The six balance laws below
are in integral form, so changing a rate at a null set does not alter the trajectory.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.VaccinationEffort

open Filter MeasureTheory Set
open scoped Topology

/-- Fixed group sizes, initially susceptible and infected masses, and the four contact and two
removal coefficients of equations (1)–(3). The first status in `betaUV`, for instance, is the
recipient's (unvaccinated) and the second is the source's (vaccinated). -/
structure Model (ι : Type*) where
  size : ι → ℝ
  initialS : ι → ℝ
  initialI : ι → ℝ
  betaUU : ι → ι → ℝ
  betaUV : ι → ι → ℝ
  betaVU : ι → ι → ℝ
  betaVV : ι → ι → ℝ
  muU : ι → ℝ
  muV : ι → ℝ

/-- Masses in the six compartments of a group, with the order of the last three mirroring the
first three. A person vaccinated after infection stays in the original infection cohort. -/
structure Mass where
  s : ℝ
  i : ℝ
  r : ℝ
  sv : ℝ
  iv : ℝ
  rv : ℝ

variable {ι : Type*} [Fintype ι]

/-- Common initial conditions and local effectiveness. Vaccination cannot increase either
side of a contact coefficient; there is no ordering between `betaUV` and `betaVU`. -/
structure Model.Valid (m : Model ι) : Prop where
  normalized : ∑ g, m.size g = 1
  initial : ∀ g, 0 ≤ m.initialS g ∧ 0 ≤ m.initialI g ∧ m.initialS g + m.initialI g = m.size g
  protection : ∀ g j, 0 ≤ m.betaVV g j ∧ m.betaVV g j ≤ m.betaUV g j ∧
    m.betaVV g j ≤ m.betaVU g j ∧ m.betaUV g j ≤ m.betaUU g j ∧ m.betaVU g j ≤ m.betaUU g j
  removal : ∀ g, 0 < m.muU g ∧ m.muU g ≤ m.muV g

/-- Cumulative effort on `[0,t]`. The model only uses this at nonnegative times. -/
noncomputable def cumulative (u : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, u s

/-- Susceptible share of first doses under random assignment within the not-yet-vaccinated
population. Real division gives zero when all members have been vaccinated, as in §2.1. -/
noncomputable def susceptibleDoses (rate susceptible remaining : ℝ) : ℝ :=
  rate * susceptible / remaining

/-- Standard per-susceptible effort from equation (4), written in cumulative coordinates. -/
noncomputable def standardDoses (size integratedHazard : ℝ) : ℝ :=
  size * (1 - Real.exp (-integratedHazard))

/-- Equation (4): differentiating the cumulative conversion gives the standard per-capita
rate times the remaining population. This identity does not require division at exhaustion. -/
theorem hasDerivAt_standardDoses (size : ℝ) {w : ℝ → ℝ} {u t : ℝ} (hw : HasDerivAt w u t) :
    HasDerivAt (fun s => standardDoses size (w s)) ((size - standardDoses size (w t)) * u) t := by
  have h := ((hw.neg.exp.const_sub 1).const_mul size)
  convert h using 1 <;> dsimp [standardDoses]
  ring

/-- An integral balance law on the physical time axis. Local integrability is part of the law,
not inferred from a totalized integral. -/
def Balance (x f : ℝ → ℝ) (initial : ℝ) : Prop :=
  ∀ t ≥ 0, IntervalIntegrable f volume 0 t ∧ x t = initial + cumulative f t

/-- Physical trajectories have nonnegative mass in each compartment. -/
def Mass.Nonnegative (x : Mass) : Prop :=
  0 ≤ x.s ∧ 0 ≤ x.i ∧ 0 ≤ x.r ∧ 0 ≤ x.sv ∧ 0 ≤ x.iv ∧ 0 ≤ x.rv

/-- Equations (1)–(2), in integral form on the nonnegative compartment space, for random
first-dose allocation. Only susceptibles move between vaccination cohorts. There is no transfer
between the two removed compartments. -/
def Model.Solves (m : Model ι) (u : ι → ℝ → ℝ) (x : ℝ → ι → Mass) : Prop :=
  ∀ g,
    let a := fun t => (∑ j, (m.betaUU g j * (x t j).i + m.betaUV g j * (x t j).iv)) * (x t g).s
    let b := fun t => (∑ j, (m.betaVU g j * (x t j).i + m.betaVV g j * (x t j).iv)) * (x t g).sv
    let v := fun t => susceptibleDoses (u g t) (x t g).s (m.size g - cumulative (u g) t)
    let r := fun t => m.muU g * (x t g).i
    let z := fun t => m.muV g * (x t g).iv
    (∀ t ≥ 0, (x t g).Nonnegative) ∧
    Balance (fun t => (x t g).s) (fun t => -a t - v t) (m.initialS g) ∧
    Balance (fun t => (x t g).i) (fun t => a t - r t) (m.initialI g) ∧
    Balance (fun t => (x t g).r) r 0 ∧
    Balance (fun t => (x t g).sv) (fun t => -b t + v t) 0 ∧
    Balance (fun t => (x t g).iv) (fun t => b t - z t) 0 ∧
    Balance (fun t => (x t g).rv) z 0

/-- A policy and witnesses for its trajectory and limits. `Admissible` below binds every
witness to the rate, without choosing arbitrary values for limits that might not exist. -/
structure Program (ι : Type*) where
  rate : ι → ℝ → ℝ
  path : ℝ → ι → Mass
  removed : ι → ℝ
  removedV : ι → ℝ
  finalDoses : ι → ℝ

/-- Class `C` of §§2–3, with witnesses for the unique solution on nonnegative times and its
terminal values. Supply and delivery capacity are additional constraints of problem (6),
not premises of the comparison in Theorem 1. -/
structure Admissible (m : Model ι) (P : Program ι) : Prop where
  integrable : ∀ g, Integrable (P.rate g)
  bounded : ∀ g, ∃ K : ℝ, ∀ t, |P.rate g t| ≤ K
  nonneg : ∀ g t, 0 ≤ t → 0 ≤ P.rate g t
  groupCap : ∀ g t, 0 ≤ t → cumulative (P.rate g) t ≤ m.size g
  solves : m.Solves P.rate P.path
  unique : ∀ x, m.Solves P.rate x → EqOn x P.path (Ici 0)
  limitU : ∀ g, Tendsto (fun t => (P.path t g).r) atTop (𝓝 (P.removed g))
  limitV : ∀ g, Tendsto (fun t => (P.path t g).rv) atTop (𝓝 (P.removedV g))
  limitDoses : ∀ g, Tendsto (cumulative (P.rate g)) atTop (𝓝 (P.finalDoses g))

/-- The physical restrictions and the two aggregate resource inequalities in problem (6). -/
structure Feasible (m : Model ι) (A B : ℝ → ℝ) (P : Program ι) : Prop
    extends Admissible m P where
  capacity : ∀ t ≥ 0, ∑ g, P.rate g t ≤ A t
  supply : ∀ t ≥ 0, ∑ g, cumulative (P.rate g) t ≤ B t

/-- Nonnegative group weights and vaccinated severity multipliers in `[0,1]`. -/
structure Weights (ι : Type*) where
  weight : ι → ℝ
  severity : ι → ℝ
  weight_nonneg : ∀ g, 0 ≤ weight g
  severity_mem : ∀ g, severity g ∈ Icc 0 1

/-- Equation (6), evaluated on terminal removals, not on a finite-time prevalence or death
count. Unit weights and severity multipliers count all infections. -/
noncomputable def burden (w : Weights ι) (P : Program ι) : ℝ :=
  ∑ g, w.weight g * (P.removed g + w.severity g * P.removedV g)

/-- Groupwise terminal comparisons suffice for **all** allowed weights: the discounted count
is a convex combination of unvaccinated removals and all removals. No order of the vaccinated
removals alone is required (Appendix A, Proposition A.2.1). -/
theorem burden_le_of_terminal_comparison (w : Weights ι) {P Q : Program ι}
    (hU : ∀ g, Q.removed g ≤ P.removed g)
    (hAll : ∀ g, Q.removed g + Q.removedV g ≤ P.removed g + P.removedV g) :
    burden w Q ≤ burden w P := by
  apply Finset.sum_le_sum
  intro g _
  apply mul_le_mul_of_nonneg_left _ (w.weight_nonneg g)
  have h₁ := mul_le_mul_of_nonneg_left (hU g) (sub_nonneg.mpr (w.severity_mem g).2)
  have h₂ := mul_le_mul_of_nonneg_left (hAll g) (w.severity_mem g).1
  linarith only [h₁, h₂]

/-- Cumulative effort dominates group by group at **every** nonnegative time. This does not
compare instantaneous rates, nor does dominance of aggregate doses suffice. -/
def Dominates (Q P : Program ι) : Prop :=
  ∀ g t, 0 ≤ t → cumulative (P.rate g) t ≤ cumulative (Q.rate g) t

/-- The resource data and bounded implicit maximal effort of Theorem 2. Integrals of effort
are required to exist on every finite time interval; total effort need not be integrable on
the entire half-line. The boundary uses the derivative of supply, not the supply level. -/
structure Effort (A B χ : ℝ → ℝ) : Prop where
  capacity_nonneg : ∀ t ≥ 0, 0 ≤ A t
  supply_nonneg : ∀ t ≥ 0, 0 ≤ B t
  supply_mono : MonotoneOn B (Ici 0)
  supply_diff : DifferentiableOn ℝ B (Ici 0)
  localIntegral : ∀ t ≥ 0, IntervalIntegrable χ volume 0 t
  bounded : ∃ K : ℝ, ∀ t ≥ 0, |χ t| ≤ K
  rule : ∀ t ≥ 0, χ t = if cumulative χ t < B t then A t
    else min (A t) (derivWithin B (Ici 0) t)

/-- Below available supply full effort is delivery capacity. At contact with supply the
implicit rule instead takes the smaller of capacity and supply growth. -/
theorem Effort.le_capacity {A B χ : ℝ → ℝ} (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t) :
    χ t ≤ A t := by
  rw [h.rule t ht]
  split
  · exact le_rfl
  · exact min_le_left _ _

/-- No feasible policy can exceed the full-effort cumulative envelope (the first claim of
Appendix A.5). After the last contact with supply, integrate the delivery-capacity inequality;
at the contact itself, use the cumulative-supply bound. Group caps give the separate cap of one. -/
theorem Feasible.total_le_fullEffort {m : Model ι} (hm : m.Valid) {P : Program ι}
    {A B χ : ℝ → ℝ} (hP : Feasible m A B P) (h : Effort A B χ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ g, cumulative (P.rate g) t ≤ min (cumulative χ t) 1 := by
  apply le_min _ ((Finset.sum_le_sum fun g _ => hP.groupCap g t ht).trans hm.normalized.le)
  let D := {s ∈ Icc 0 t | B s ≤ cumulative χ s}
  have hX : ContinuousOn (cumulative χ) (Icc 0 t) := by
    change ContinuousOn (fun b => ∫ x in (0 : ℝ)..b, χ x) (Icc 0 t)
    simpa only [uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' (h.localIntegral t ht) left_mem_uIcc
  have hD : IsCompact D := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le (h.supply_diff.continuousOn.mono fun _ hs => hs.1) hX)
    (fun _ hs => hs.1)
  obtain ⟨s, hs, hmax⟩ := (hD.insert 0).exists_isGreatest (insert_nonempty 0 D)
  have hsI : s ∈ Icc 0 t := by
    rcases hs with e | hmem
    · simpa only [e] using (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, ht⟩)
    · exact hmem.1
  have hstart : ∑ g, cumulative (P.rate g) s ≤ cumulative χ s := by
    rcases hs with e | hmem
    · simp [e, cumulative]
    · exact (hP.supply s hsI.1).trans hmem.2
  have hχ : IntervalIntegrable χ volume s t := (h.localIntegral t ht).mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le hsI.2]; exact Icc_subset_Icc hsI.1 le_rfl)
  have hrate : Integrable (fun r => ∑ g, P.rate g r) :=
    integrable_finsetSum _ fun g _ => hP.integrable g
  have hinc := intervalIntegral.integral_mono_on_of_le_Ioo hsI.2
    hrate.intervalIntegrable hχ (fun r hr => show (∑ g, P.rate g r) ≤ χ r from by
      have hr₀ := hsI.1.trans hr.1.le
      have hrB : cumulative χ r < B r := lt_of_not_ge fun hBr =>
        hr.1.not_ge (hmax (mem_insert_of_mem _ (show r ∈ D from ⟨⟨hr₀, hr.2.le⟩, hBr⟩)))
      rw [h.rule r hr₀, ite_eq_left hrB]
      exact hP.capacity r hr₀)
  have bridge (r : ℝ) : cumulative (fun z => ∑ g, P.rate g z) r = ∑ g, cumulative (P.rate g) r :=
    intervalIntegral.integral_finsetSum fun g _ => (hP.integrable g).intervalIntegrable
  rw [← bridge] at hstart ⊢
  unfold cumulative at hstart ⊢
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) hrate.intervalIntegrable
    hrate.intervalIntegrable, ← intervalIntegral.integral_add_adjacent_intervals
      (h.localIntegral s hsI.1) hχ]
  exact add_le_add hstart hinc

/-- Once a terminal dose total is reached, its capped cumulative curve stays at that total.
This is the finite-stop reading of Theorem 3; it does not assert that a finite hit exists. -/
theorem Effort.capped_eq_after {A B χ : ℝ → ℝ} (h : Effort A B χ) {target τ t : ℝ}
    (hτ : 0 ≤ τ) (ht : τ ≤ t) (hit : target ≤ cumulative χ τ) :
    min (cumulative χ t) target = target := by
  apply min_eq_right
  apply hit.trans
  have hi : IntervalIntegrable χ volume τ t := (h.localIntegral t (hτ.trans ht)).mono_set (by
    rw [uIcc_of_le ht, uIcc_of_le (hτ.trans ht)]; exact Icc_subset_Icc hτ le_rfl)
  have hnon := intervalIntegral.integral_nonneg (μ := volume) (f := χ) ht fun s hs => by
    rw [h.rule s (hτ.trans hs.1)]
    split
    · exact h.capacity_nonneg s (hτ.trans hs.1)
    · exact le_min (h.capacity_nonneg s (hτ.trans hs.1)) h.supply_mono.derivWithin_nonneg
  unfold cumulative
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.localIntegral τ hτ) hi]
  exact le_add_of_nonneg_right hnon

/-- More cumulative doses implies the terminal dose order at each group. This conclusion
uses the limit witnesses and does not compare instantaneous rates at any time. -/
theorem Dominates.finalDoses_le {m : Model ι} {P Q : Program ι} (h : Dominates Q P)
    (hP : Admissible m P) (hQ : Admissible m Q) (g : ι) : P.finalDoses g ≤ Q.finalDoses g :=
  le_of_tendsto_of_tendsto (hP.limitDoses g) (hQ.limitDoses g)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => h g t ht)

/-- A feasible minimizer of the specified objective on the common resource constraints. -/
def Optimal (m : Model ι) (A B : ℝ → ℝ) (J : Program ι → ℝ) (P : Program ι) : Prop :=
  Feasible m A B P ∧ IsMinOn J {Q | Feasible m A B Q} P

/-- Adding an arbitrary cost of the **vector** of final group doses preserves the improvement
when that whole vector is unchanged. Equal totals alone would not suffice. -/
theorem optimal_of_same_finalDoses {m : Model ι} {A B : ℝ → ℝ} (w : Weights ι)
    (F : (ι → ℝ) → ℝ) {P Q : Program ι}
    (hP : Optimal m A B (fun V => burden w V + F V.finalDoses) P)
    (hQ : Feasible m A B Q) (hd : Q.finalDoses = P.finalDoses) (hb : burden w Q ≤ burden w P) :
    Optimal m A B (fun V => burden w V + F V.finalDoses) Q := by
  refine ⟨hQ, isMinOn_iff.mpr fun V hV => ?_⟩
  change burden w Q + F Q.finalDoses ≤ burden w V + F V.finalDoses
  rw [hd]
  exact (add_le_add_left hb _).trans (isMinOn_iff.mp hP.2 V hV)

end Domains.Biology.Epidemiology.VaccinationEffort
