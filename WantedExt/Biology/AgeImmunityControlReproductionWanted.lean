/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace WantedExt.Biology.AgeImmunityControlReproductionWanted

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix

/-- Total population of each age at a disease-free state with five susceptible classes. -/
noncomputable def agePopulation {N : ℕ} (T : Fin 5 → Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ := ∑ i, T i k

/-- Contact-weighted population in the denominator of proportionate mixing. -/
noncomputable def contactPopulation {N : ℕ} (A : Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ) : ℝ := ∑ k, A k * agePopulation T k

/-- Aging inflow from the preceding age; the first age has no inflow. -/
noncomputable def agingInflow {N : ℕ} (τ x : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  ∑ m, if m.val + 1 = k.val then τ m * x m else 0

/-- Susceptible balance at a disease-free equilibrium. Classes `0,...,4` are naive,
partially immune, moderately immune, recently vaccinated and fully immune. Births enter
class `0` at age `0`; primary vaccination enters class `3`, and boosters enter class `4`. -/
noncomputable def diseaseFreeBalance {N : ℕ} (τ μ f : Fin (N + 1) → ℝ)
    (ω : Fin 5 → Fin (N + 1) → ℝ) (ρ : Fin 4 → Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ) (i : Fin 5) (k : Fin (N + 1)) : ℝ :=
  agingInflow τ (T i) k +
    (if i = 0 ∧ k = 0 then ∑ m, f m * agePopulation T m else 0) +
    (∑ l, if l.val = i.val + 1 then ω l k * T l k else 0) +
    (if i = 3 then ρ 0 k * T 0 k else 0) +
    (if i = 4 then ∑ j : Fin 4, if j ≠ 0 then ρ j k * T j.castSucc k else 0
      else 0) -
    (τ k + μ k + ω i k) * T i k -
    ∑ j : Fin 4, if j.castSucc = i then ρ j k * T i k else 0

/-- All five susceptible balance equations hold, with every infected compartment zero. -/
def IsDiseaseFreeEquilibrium {N : ℕ} (τ μ f : Fin (N + 1) → ℝ)
    (ω : Fin 5 → Fin (N + 1) → ℝ) (ρ : Fin 4 → Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ) : Prop :=
  ∀ i k, diseaseFreeBalance τ μ f ω ρ T i k = 0

/-- Derivative of new infections at the disease-free equilibrium under proportionate mixing. -/
noncomputable def infectionMatrix {N : ℕ} (A : Fin (N + 1) → ℝ)
    (α β : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ) :
    Matrix (Fin 4 × Fin (N + 1)) (Fin 4 × Fin (N + 1)) ℝ :=
  fun p q => α p.1 p.2 * A p.2 * T p.1.castSucc p.2 * A q.2 * β q.1 q.2 /
    contactPopulation A T

/-- Removal and aging matrix of the infected equations, with aging rates `τ`, death rates `μ` and
recovery rates `γ`, indexed by pairs $(j, k)$ of an infected immunity class `j` and an age group
`k`: its diagonal entry at $(j, k)$ is $\tau_k + \mu_k + \gamma_{jk}$, its entry in row $(j, k + 1)$
and column $(j, k)$ is $-\tau_k$, and every other entry is zero. -/
noncomputable def transferMatrix {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) :
    Matrix (Fin 4 × Fin (N + 1)) (Fin 4 × Fin (N + 1)) ℝ :=
  fun p q => if p = q then τ p.2 + μ p.2 + γ p.1 p.2
    else if p.1 = q.1 ∧ q.2.val + 1 = p.2.val then -τ q.2 else 0

/-- Mean time spent infected in an age and immunity class before removal or aging. -/
noncomputable def residenceTime {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) (j : Fin 4) (m : Fin (N + 1)) : ℝ :=
  (τ m + μ m + γ j m)⁻¹

/-- Probability of progressing, still infected in class `j`, from age group `k` to age group `m`:
the product over $s = k, \dots, m - 1$ of $\tau_s / (\tau_s + \mu_s + \gamma_{js})$, with aging
rates `τ`, death rates `μ` and recovery rates `γ`. The product is empty, and equals one, when
$m \le k$; it is a probability only for $k \le m$. -/
noncomputable def agingSurvival {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) (j : Fin 4) (k m : Fin (N + 1)) : ℝ :=
  ∏ s ∈ Finset.Ico k m, τ s * residenceTime τ μ γ j s

/-- The contribution of infection starting in infected class `j` at age group `k` and transmitting
at age group `m`:
$\alpha_{jk} \cdot A_k \cdot A_m \cdot \beta_{jm} \cdot d \cdot T_j(k) \cdot \pi / D$, where `α` is
susceptibility, `A` the per capita contact rate, `β` infectivity,
$d = 1 / (\tau_m + \mu_m + \gamma_{jm})$ the residence time, `π` the aging survival from `k` to `m`,
$T_j(k)$ the disease-free size of susceptible class `j` at age group `k`, and `D` the
contact-weighted population $\sum_r A_r \cdot P_r$ with $P_r$ the size of age group `r`. The
source's ratio of the contact share of class `j` at age `m` to that class's size is read as
$A_m / D$, also when that class is empty. -/
noncomputable def ageContribution {N : ℕ} (τ μ A : Fin (N + 1) → ℝ)
    (α β γ : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ)
    (j : Fin 4) (k m : Fin (N + 1)) : ℝ :=
  (α j k * A k * A m * β j m * residenceTime τ μ γ j m * T j.castSucc k /
    contactPopulation A T) * agingSurvival τ μ γ j k m

/-- New-infection matrix of the naive-only infected subsystem. -/
noncomputable def basicInfectionMatrix {N : ℕ} (A : Fin (N + 1) → ℝ)
    (α β : Fin 4 → Fin (N + 1) → ℝ) (T : Fin 5 → Fin (N + 1) → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun k m => infectionMatrix A α β T (0, k) (0, m)

/-- Removal and aging matrix of the naive-only infected subsystem. -/
noncomputable def basicTransferMatrix {N : ℕ} (τ μ : Fin (N + 1) → ℝ)
    (γ : Fin 4 → Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun k m => transferMatrix τ μ γ (0, k) (0, m)

/-- The control reproduction number for an age- and immunity-structured epidemic under
proportionate mixing is the sum over four infected immunity classes, initiating ages, and
the same or later transmitting ages of susceptibility, contacts, infectivity, residence time,
aging survival, and the initiating disease-free class size, divided by total contact-weighted
population. Empty initiating classes contribute zero. When all vaccination rates vanish
and non-naive susceptible exit rates are positive, only the naive susceptible class is
populated at equilibrium. The control reproduction number then equals the basic reproduction
number of the naive-only subsystem and the same sum restricted to that class.

There are `N + 1` age groups and five susceptible immunity classes, and the class sizes form
a disease-free equilibrium. All rates, contact rates, susceptibilities, infectivities and
equilibrium sizes are nonnegative; the mixing denominator and infected exit rates are positive.
In the no-vaccination refinement, positive non-naive susceptible exit rates make the
disease-free equilibrium recursions well-defined. The final age has no aging outflow,
and naive immunity does not wane.
No individual immunity class is required to have positive population.

Source: R. M. Carlsson, L. M. Childs, Z. Feng, J. W. Glasser, J. M. Heffernan, J. Li and
G. Röst, "Modeling the waning and boosting of immunity from infection or vaccination",
Journal of Theoretical Biology (2020), Sections 2.1–2.2, Section 3.2, Theorem 1,
and Appendix B, https://doi.org/10.1016/j.jtbi.2020.110265. -/
public theorem_wanted controlReproductionNumber_eq (N : ℕ)
    (τ μ f A : Fin (N + 1) → ℝ) (α β γ : Fin 4 → Fin (N + 1) → ℝ)
    (ω : Fin 5 → Fin (N + 1) → ℝ) (ρ : Fin 4 → Fin (N + 1) → ℝ)
    (T : Fin 5 → Fin (N + 1) → ℝ)
    (hτ : ∀ k, 0 ≤ τ k) (hμ : ∀ k, 0 ≤ μ k) (hf : ∀ k, 0 ≤ f k)
    (hA : ∀ k, 0 ≤ A k) (hα : ∀ j k, 0 ≤ α j k) (hβ : ∀ j k, 0 ≤ β j k)
    (hγ : ∀ j k, 0 ≤ γ j k) (hω : ∀ i k, 0 ≤ ω i k) (hρ : ∀ j k, 0 ≤ ρ j k)
    (hT : ∀ i k, 0 ≤ T i k) (hτLast : τ (Fin.last N) = 0)
    (hωNaive : ∀ k, ω 0 k = 0)
    (hExit : ∀ j k, 0 < τ k + μ k + γ j k)
    (hMixing : 0 < contactPopulation A T)
    (hEquilibrium : IsDiseaseFreeEquilibrium τ μ f ω ρ T) :
    R0 (infectionMatrix A α β T) (transferMatrix τ μ γ) =
      ∑ j, ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
        ageContribution τ μ A α β γ T j k m ∧
    (∀ j k m, T j.castSucc k = 0 → ageContribution τ μ A α β γ T j k m = 0) ∧
    (∀ (hNoVaccination : ∀ j k, ρ j k = 0)
      (hSusceptibleExit : ∀ i k, i ≠ 0 → 0 < τ k + μ k + ω i k),
      (∀ i k, i ≠ 0 → T i k = 0) ∧
      R0 (infectionMatrix A α β T) (transferMatrix τ μ γ) =
        R0 (basicInfectionMatrix A α β T) (basicTransferMatrix τ μ γ) ∧
      R0 (infectionMatrix A α β T) (transferMatrix τ μ γ) =
        ∑ k, ∑ m ∈ Finset.univ.filter (fun m => k ≤ m),
          ageContribution τ μ A α β γ T 0 k m)

end WantedExt.Biology.AgeImmunityControlReproductionWanted
