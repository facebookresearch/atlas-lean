/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.MonotoneConvergence
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# N-strain SIS model with co-colonization

Hosts are susceptible, singly colonized, or colonized twice. Co-colonized hosts transmit each of
their two strains with probability `1/2`. The strain's share of double colonization is
`D_i = (∑ j, (I_ij + I_ji)) / 2`; thus `J_i = I_i + D_i` and `F_i = β J_i`.
The sum of the `J_i` equals the total colonized fraction `T`.

## Conventions

Compartments are population fractions in the model, and strains are indexed by `Fin N`.
The pair `(i, j)` records acquisition order; diagonal pairs are included and count once in `J_i`.
Transmission `β` and clearance `γ` are shared across strains. Recruitment is set to mortality `d`
from the start (`r = d`); the total exit rate from each colonized compartment is `m = γ + d`.
The solution predicate imposes the equations only, with two-sided derivatives even at `t = 0`.
Nonnegative, normalized compartments, positive `K_ij`, and positive strain count are biological
conventions, not needed for the algebraic identities. Endemic neutral results use `m > 0`,
`β / m > 1`, and `k > 0`. The published rendering of (7) garbles the lower-left coefficient.
It is `-β k T*/2`, as follows from the `J_i` equation in (6).

## Main definitions

* `carriage`: the strain-specific transmitting share `J_i`.
* `colonized`: the total fraction `T` with at least one colonization.
* `IsSolution`: the equations for susceptible, singly colonized, and co-colonized hosts.
* `IsPhysicalSolution`: admissible rates, nonnegative compartments, and initial normalization.

## Main results

* `IsSolution.hasDerivAt_aggregate`: the two equations for `S` and `T`, independent of `K`.
* `endemic_equilibrium`: the aggregate field vanishes at `(1/R₀, 1 - 1/R₀)` for `R₀ > 1`.
* `endemic_equilibrium_iff`: this is the only aggregate equilibrium with `T ≠ 0`.
* `IsSolution.double_eq_of_stationary`: the algebraic formula for co-colonization at equilibrium.
* `IsSolution.neutral_single_total`: exact relaxation of the total singles on the endemic slice.
* `IsSolution.total_sub_one`, `IsSolution.total_eq_one`: relaxation to unit population and
  preservation of unit population when it holds initially.
* `IsSolution.neutral_modes`: conservation of `z_i` and exponential decay of `H_i` on the
  endemic slice where total singles are at equilibrium.
* `IsPhysicalSolution.neutral_tendsto_frequencies`: common limiting strain frequencies for
  arbitrary initial total singles on the endemic slice.

## References

S. Madec and E. Gjini, *Predicting N-strain coexistence from co-colonization interactions:
epidemiology meets ecology and the replicator equation*, Bull. Math. Biol. 82 (2020), article 142.
Section 2, model (1); Section 3.1, equations (2)–(9). <https://doi.org/10.1007/s11538-020-00816-w>
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Domains.Biology.Epidemiology.CoColonizationSIS

open MathlibExt.Biology.Biophysics.CompartmentKinetics
  (amount_bolus amount_eq_of_ne_zero tendsto_exp_neg_mul)

/-- The transmitting share `J_i` is the singly colonized share plus half of each ordered
co-colonization share containing `i`. The diagonal term `I_ii` counts once. -/
noncomputable def carriage {N : ℕ}
    (I : ℝ → Fin N → ℝ) (I₂ : ℝ → Fin N → Fin N → ℝ)
    (t : ℝ) (i : Fin N) : ℝ :=
  I t i + (∑ j, (I₂ t i j + I₂ t j i)) / 2

/-- The total colonized fraction `T` is the sum of all single and double compartments. -/
noncomputable def colonized {N : ℕ}
    (I : ℝ → Fin N → ℝ) (I₂ : ℝ → Fin N → Fin N → ℝ) (t : ℝ) : ℝ :=
  (∑ i, I t i) + ∑ i, ∑ j, I₂ t i j

/-- With transmission `β`, clearance `γ`, equal recruitment and mortality `d`, and
co-colonization factors `K`, `S`, `I` and `I₂` solve the N-strain SIS equations for `t ≥ 0`.
The force of infection for strain `i` is `β * carriage I I₂ t i`.
The predicate imposes neither signs nor normalization. -/
structure IsSolution {N : ℕ} (β γ d : ℝ) (K : Fin N → Fin N → ℝ)
    (S : ℝ → ℝ) (I : ℝ → Fin N → ℝ)
    (I₂ : ℝ → Fin N → Fin N → ℝ) : Prop where
  /-- Susceptibles gain recruits and cleared hosts and lose hosts to infection and mortality. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t →
    HasDerivAt S
      (d - S t * (∑ j, β * carriage I I₂ t j) - d * S t + γ * (1 - S t)) t
  /-- Single colonization gains first acquisitions and loses hosts to second acquisition,
  clearance, and mortality. -/
  hasDerivAt_single : ∀ t, 0 ≤ t → ∀ i, HasDerivAt (fun s => I s i)
    (β * carriage I I₂ t i * S t - I t i * (∑ j, K i j * (β * carriage I I₂ t j)) -
      (γ + d) * I t i) t
  /-- Double colonization gains second acquisitions and loses hosts to clearance and mortality. -/
  hasDerivAt_double : ∀ t, 0 ≤ t → ∀ i j, HasDerivAt (fun s => I₂ s i j)
    (I t i * K i j * (β * carriage I I₂ t j) - (γ + d) * I₂ t i j) t

/-- A physical solution has at least one strain, nonnegative rates with positive total exit rate,
positive co-colonization factors, and nonnegative compartments at nonnegative times.
The initial fractions sum to one; `IsSolution.total_eq_one` propagates this normalization. -/
structure IsPhysicalSolution {N : ℕ} (β γ d : ℝ) (K : Fin N → Fin N → ℝ)
    (S : ℝ → ℝ) (I : ℝ → Fin N → ℝ) (I₂ : ℝ → Fin N → Fin N → ℝ) : Prop
    extends IsSolution β γ d K S I I₂ where
  /-- There is at least one strain. -/
  strains_pos : 0 < N
  /-- Transmission is nonnegative. -/
  transmission_nonneg : 0 ≤ β
  /-- Clearance is nonnegative. -/
  clearance_nonneg : 0 ≤ γ
  /-- Mortality and recruitment are nonnegative. -/
  mortality_nonneg : 0 ≤ d
  /-- Colonized hosts leave their compartment through clearance or mortality at positive rate. -/
  exit_pos : 0 < γ + d
  /-- All ordered co-colonization factors are positive. -/
  factors_pos : ∀ i j, 0 < K i j
  /-- The susceptible fraction is nonnegative. -/
  susceptible_nonneg : ∀ t, 0 ≤ t → 0 ≤ S t
  /-- Every singly colonized fraction is nonnegative. -/
  single_nonneg : ∀ t, 0 ≤ t → ∀ i, 0 ≤ I t i
  /-- Every doubly colonized fraction is nonnegative. -/
  double_nonneg : ∀ t, 0 ≤ t → ∀ i j, 0 ≤ I₂ t i j
  /-- The initial population fractions sum to one. -/
  initial_total : S 0 + colonized I I₂ 0 = 1

variable {N : ℕ} {β γ d k : ℝ} {K : Fin N → Fin N → ℝ}
  {S : ℝ → ℝ} {I : ℝ → Fin N → ℝ} {I₂ : ℝ → Fin N → Fin N → ℝ}

private theorem sum_carriage (t : ℝ) :
    (∑ i, carriage I I₂ t i) = colonized I I₂ t := by
  simp only [carriage, colonized, Finset.sum_add_distrib, div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => I₂ t j i)]
  ring

private theorem transmission_at_endemic (hR : 1 < β / (γ + d)) :
    β * (1 / (β / (γ + d))) = γ + d := by
  have hβ : β ≠ 0 := by
    intro h
    norm_num [h] at hR
  rw [one_div, inv_div]
  field_simp

/-- Above threshold (`R₀ = β / m > 1`, `m = γ + d > 0`), the aggregate endemic state
`(S*, T*) = (1 / R₀, 1 - 1 / R₀)` has `T* > 0` and both aggregate derivatives vanish. -/
theorem endemic_equilibrium (hm : 0 < γ + d) (hR : 1 < β / (γ + d)) :
    let Sstar := 1 / (β / (γ + d))
    let Tstar := 1 - Sstar
    0 < Tstar ∧ (γ + d) * (1 - Sstar) - β * Sstar * Tstar = 0 ∧
      β * Sstar * Tstar - (γ + d) * Tstar = 0 := by
  have hRpos := hm.trans ((one_lt_div hm).mp hR)
  have hT : 1 / (β / (γ + d)) < 1 :=
    (div_lt_iff₀ (div_pos hRpos hm)).2 (by simpa using hR)
  exact ⟨sub_pos.mpr hT, by rw [transmission_at_endemic hR, sub_self],
    by rw [transmission_at_endemic hR, sub_self]⟩

/-- For `m = γ + d > 0` and `R₀ = β / m > 1`, the only aggregate equilibrium with `T ≠ 0`
is `(1 / R₀, 1 - 1 / R₀)`. -/
theorem endemic_equilibrium_iff (hm : 0 < γ + d) (hR : 1 < β / (γ + d))
    {s T : ℝ} (hT : T ≠ 0) :
    ((γ + d) * (1 - s) - β * s * T = 0 ∧ β * s * T - (γ + d) * T = 0) ↔
      s = 1 / (β / (γ + d)) ∧ T = 1 - 1 / (β / (γ + d)) := by
  constructor
  · rintro ⟨hS', hT'⟩
    have hsum : (γ + d) * (1 - s - T) = 0 := by
      linear_combination hS' + hT'
    rw [← sub_mul] at hT'
    have hβs : β * s = γ + d := sub_eq_zero.mp ((mul_eq_zero.mp hT').resolve_right hT)
    have hβ : 0 < β := hm.trans ((one_lt_div hm).mp hR)
    have hs : s = 1 / (β / (γ + d)) :=
      mul_left_cancel₀ hβ.ne' (hβs.trans (transmission_at_endemic hR).symm)
    have htotal := (mul_eq_zero.mp hsum).resolve_left hm.ne'
    rw [hs] at htotal
    exact ⟨hs, (sub_eq_zero.mp htotal).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact (endemic_equilibrium hm hR).2

namespace IsSolution

/-- Write `m = γ + d` and `T = (∑ i, I_i) + (∑ i, ∑ j, I_ij)`.
The aggregate equations are `S' = m (1 - S) - β S T` and `T' = β S T - m T`, regardless of `K`. -/
theorem hasDerivAt_aggregate (h : IsSolution β γ d K S I I₂) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt S ((γ + d) * (1 - S t) - β * S t * colonized I I₂ t) t ∧
    HasDerivAt (colonized I I₂)
      (β * S t * colonized I I₂ t - (γ + d) * colonized I I₂ t) t := by
  have hsum : (∑ j, β * carriage I I₂ t j) = β * colonized I I₂ t := by
    rw [← Finset.mul_sum, sum_carriage]
  constructor
  · refine (h.hasDerivAt_susceptible t ht).congr_deriv ?_
    rw [hsum]
    ring
  · have hi := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h.hasDerivAt_single t ht i
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => h.hasDerivAt_double t ht i j
    refine (hi.add hd).congr_deriv ?_
    have htransfer :
        (∑ i, I t i * ∑ j, K i j * (β * carriage I I₂ t j)) =
          ∑ i, ∑ j, I t i * K i j * (β * carriage I I₂ t j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    simp only [Finset.sum_sub_distrib, htransfer, ← Finset.mul_sum, ← Finset.sum_mul, hsum,
      colonized]
    ring

/-- The excess population fraction `S + T - 1` obeys exact exponential relaxation at rate
`m = γ + d`, regardless of the co-colonization factors. -/
theorem total_sub_one (h : IsSolution β γ d K S I I₂) {t : ℝ} (ht : 0 ≤ t) :
    S t + colonized I I₂ t - 1 =
      Real.exp (-(γ + d) * t) * (S 0 + colonized I I₂ 0 - 1) := by
  have hw : MathlibExt.Biology.Biophysics.CompartmentKinetics.IsSolution (γ + d) 0
      (fun s => S s + colonized I I₂ s - 1) := by
    intro s hs
    obtain ⟨hS, hT⟩ := h.hasDerivAt_aggregate hs
    exact ((hS.add hT).sub_const 1).congr_deriv (by ring)
  rw [hw.eq_amount ht, amount_bolus, mul_comm]

/-- Initial normalization `S(0) + T(0) = 1` implies `S(t) + T(t) = 1` for all `t ≥ 0`. -/
theorem total_eq_one (h : IsSolution β γ d K S I I₂)
    (h₀ : S 0 + colonized I I₂ 0 = 1) {t : ℝ} (ht : 0 ≤ t) :
    S t + colonized I I₂ t = 1 := by
  have he := h.total_sub_one ht
  rw [h₀, sub_self, mul_zero] at he
  exact sub_eq_zero.mp he

/-- If a co-colonization compartment is stationary at time `t ≥ 0` and `m = γ + d > 0`,
its value is `I_ij = (β / m) I_i K_ij J_j`. In particular this holds at a full equilibrium. -/
theorem double_eq_of_stationary (h : IsSolution β γ d K S I I₂) (hm : 0 < γ + d)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) (hstationary : HasDerivAt (fun s => I₂ s i j) 0 t) :
    I₂ t i j = β / (γ + d) * I t i * K i j * carriage I I₂ t j := by
  have heq := (h.hasDerivAt_double t ht i j).unique hstationary
  calc
    I₂ t i j = (I t i * K i j * (β * carriage I I₂ t j)) / (γ + d) := by
      apply (eq_div_iff hm.ne').2
      linear_combination -heq
    _ = β / (γ + d) * I t i * K i j * carriage I I₂ t j := by ring

private theorem neutral_single_at (h : IsSolution β γ d (fun _ _ => k) S I I₂) {t Tstar : ℝ}
    (ht : 0 ≤ t) (hs : β * S t = γ + d) (hT : colonized I I₂ t = Tstar) (i : Fin N) :
    HasDerivAt (fun s => I s i)
      ((γ + d) * carriage I I₂ t i - (γ + d + β * k * Tstar) * I t i) t := by
  refine (h.hasDerivAt_single t ht i).congr_deriv ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_carriage, hT]
  linear_combination carriage I I₂ t i * hs

private theorem neutral_carriage_at (h : IsSolution β γ d (fun _ _ => k) S I I₂) {t Tstar : ℝ}
    (ht : 0 ≤ t) (hs : β * S t = γ + d)
    (hT : colonized I I₂ t = Tstar) (i : Fin N) :
    HasDerivAt (fun s => carriage I I₂ s i)
      (β * k / 2 * ((∑ j, I t j) * carriage I I₂ t i - Tstar * I t i)) t := by
  let J : Fin N → ℝ := carriage I I₂ t
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (h.hasDerivAt_double t ht i j).add (h.hasDerivAt_double t ht j i)
  have hout : (∑ j, I t i * k * (β * J j)) = I t i * k * (β * Tstar) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    change I t i * k * (β * (∑ j, carriage I I₂ t j)) = _
    rw [sum_carriage, hT]
  refine ((h.neutral_single_at ht hs hT i).add (hd.div_const 2)).congr_deriv ?_
  change (γ + d) * J i - (γ + d + β * k * Tstar) * I t i +
    (∑ j, (I t i * k * (β * J j) - (γ + d) * I₂ t i j +
      (I t j * k * (β * J i) - (γ + d) * I₂ t j i))) / 2 = _
  have hrates : (∑ j, (I t i * k * (β * J j) - (γ + d) * I₂ t i j +
      (I t j * k * (β * J i) - (γ + d) * I₂ t j i))) =
      I t i * k * (β * Tstar) + (∑ j, I t j) * (k * (β * J i)) -
        (γ + d) * (∑ j, (I₂ t i j + I₂ t j i)) := by
    calc
      _ = ∑ j, (I t i * k * (β * J j) + I t j * (k * (β * J i)) -
          (γ + d) * (I₂ t i j + I₂ t j i)) := Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hout, ← Finset.sum_mul,
        ← Finset.mul_sum]
  rw [hrates]
  simp only [J, carriage]
  ring

private theorem neutral_frequency_derivatives (h : IsSolution β γ d (fun _ _ => k) S I I₂)
    {t Tstar Istar : ℝ} (ht : 0 ≤ t) (hs : β * S t = γ + d)
    (hT : colonized I I₂ t = Tstar) (hT₀ : Tstar ≠ 0) (hI₀ : Istar ≠ 0)
    (hbal : (γ + d + β * k * Tstar) * Istar = (γ + d) * Tstar) (i : Fin N) :
    let a := γ + d + β * k * Tstar
    let x := fun s => I s i / Istar
    let y := fun s => carriage I I₂ s i / Tstar
    HasDerivAt x (a * (y t - x t)) t ∧
      HasDerivAt y (β * k / 2 * ((∑ j, I t j) * y t - Istar * x t)) t := by
  intro a x y
  have hratio : (γ + d) / Istar = a / Tstar :=
    (div_eq_div_iff hI₀ hT₀).2 hbal.symm
  constructor
  · refine ((h.neutral_single_at ht hs hT i).div_const Istar).congr_deriv ?_
    change ((γ + d) * carriage I I₂ t i - a * I t i) / Istar =
      a * (carriage I I₂ t i / Tstar - I t i / Istar)
    rw [sub_div, ← div_mul_eq_mul_div, hratio]
    ring
  · refine ((h.neutral_carriage_at ht hs hT i).div_const Tstar).congr_deriv ?_
    dsimp only [x, y]
    field_simp [hI₀, hT₀]

/-- With `K_ij = k > 0`, `m = γ + d > 0`, and `R₀ = β / m > 1`, on the aggregate endemic slice
`(S, T) = (1 / R₀, T*)` with `T* = 1 - 1 / R₀`, the total singly colonized prevalence satisfies
`I(t) = I* + exp (-(m + β k T*) t) (I(0) - I*)` for `t ≥ 0`,
where `I* = m T* / (m + β k T*)`. -/
theorem neutral_single_total (h : IsSolution β γ d (fun _ _ => k) S I I₂)
    (hm : 0 < γ + d) (hR : 1 < β / (γ + d)) (hk : 0 < k)
    (hST : ∀ s, 0 ≤ s → S s = 1 / (β / (γ + d)) ∧
      colonized I I₂ s = 1 - 1 / (β / (γ + d))) {t : ℝ} (ht : 0 ≤ t) :
    let Tstar := 1 - 1 / (β / (γ + d))
    let a := γ + d + β * k * Tstar
    let Istar := (γ + d) * Tstar / a
    (∑ i, I t i) = Istar + Real.exp (-a * t) * ((∑ i, I 0 i) - Istar) := by
  intro Tstar a Istar
  have hβ : 0 < β := hm.trans ((one_lt_div hm).mp hR)
  have hT : 0 < Tstar := (endemic_equilibrium hm hR).1
  have ha : 0 < a := by dsimp [a]; positivity
  have htotal : MathlibExt.Biology.Biophysics.CompartmentKinetics.IsSolution
      a ((γ + d) * Tstar) (fun s => ∑ i, I s i) := by
    intro s hs
    obtain ⟨hS, hTs⟩ := hST s hs
    have hβS : β * S s = γ + d := by rw [hS, transmission_at_endemic hR]
    have hi := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      h.neutral_single_at hs hβS hTs i
    refine hi.congr_deriv ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_carriage, hTs]
  rw [htotal.eq_amount ht, amount_eq_of_ne_zero ha.ne']
  exact congrArg (Istar + ·) (mul_comm _ _)

/-- On the neutral endemic slice with initial total singly colonized prevalence `I*`, the
strain coordinate `z_i` of equation (8) is conserved and the `z_i` sum to `1`.
The other coordinate satisfies `H_i(t) = H_i(0) exp (-ξ t)` for `t ≥ 0`,
where `ξ = m + β k T* - β k I*/2 > 0`.
Here `T* = 1 - 1 / R₀`, `I* = m T* / (m + β k T*)`, `m = γ + d > 0`, `k > 0`, and `R₀ > 1`. -/
theorem neutral_modes (h : IsSolution β γ d (fun _ _ => k) S I I₂)
    (hm : 0 < γ + d) (hR : 1 < β / (γ + d)) (hk : 0 < k)
    (hST : ∀ s, 0 ≤ s → S s = 1 / (β / (γ + d)) ∧
      colonized I I₂ s = 1 - 1 / (β / (γ + d))) :
    let Tstar := 1 - 1 / (β / (γ + d))
    let a := γ + d + β * k * Tstar
    let Istar := (γ + d) * Tstar / a
    let Δ := 2 * Tstar ^ 2 - (Tstar - Istar) * Istar
    let ξ := a - β * k * Istar / 2
    let H := fun s i => (Istar * Tstar / Δ) * (I s i / Istar - carriage I I₂ s i / Tstar)
    let z := fun s i => I s i / Istar +
      (2 * Tstar ^ 2 / Δ) * (carriage I I₂ s i / Tstar - I s i / Istar)
    ((∑ i, I 0 i) = Istar) →
    0 < ξ ∧ ∀ t, 0 ≤ t → (∑ i, z t i) = 1 ∧
      ∀ i, z t i = z 0 i ∧ H t i = H 0 i * Real.exp (-ξ * t) := by
  intro Tstar a Istar Δ ξ H z hI₀
  have hI (s : ℝ) (hs : 0 ≤ s) : (∑ i, I s i) = Istar := by
    have he := h.neutral_single_total hm hR hk hST hs
    change (∑ i, I s i) = Istar + Real.exp (-a * s) * ((∑ i, I 0 i) - Istar) at he
    simpa [hI₀] using he
  have hβ : 0 < β := hm.trans ((one_lt_div hm).mp hR)
  have hT : 0 < Tstar := (endemic_equilibrium hm hR).1
  have hc : 0 < β * k := mul_pos hβ hk
  have hpos : 0 < β * k * Tstar := mul_pos hc hT
  have ha : 0 < a := by dsimp [a]; positivity
  have hIp : 0 < Istar := div_pos (mul_pos hm hT) ha
  have hIl : Istar < Tstar := (div_lt_iff₀ ha).2 (by dsimp [a]; nlinarith [mul_pos hT hpos])
  have hbalance : a * Istar = (γ + d) * Tstar := by dsimp only [Istar]; field_simp
  have hD : a * (Tstar - Istar) = β * k * Tstar ^ 2 := by
    rw [mul_sub, hbalance]
    dsimp [a]
    ring
  have hb : β * k * Istar < β * k * Tstar := mul_lt_mul_of_pos_left hIl hc
  have hξ : 0 < ξ := by dsimp [ξ, a]; linarith
  have hΔ : 0 < Δ := by
    have hbound := mul_le_mul_of_nonneg_right (sub_le_self Tstar hIp.le) hIp.le
    have hstrict := mul_lt_mul_of_pos_left hIl hT
    dsimp [Δ]
    rw [pow_two]
    linarith [mul_pos hT hT]
  have hzcoef : 2 * Tstar ^ 2 / Δ * ξ = a := by
    rw [div_mul_eq_mul_div, div_eq_iff hΔ.ne']
    change 2 * Tstar ^ 2 * (a - β * k * Istar / 2) =
      a * (2 * Tstar ^ 2 - (Tstar - Istar) * Istar)
    linear_combination Istar * hD
  let x := fun s (i : Fin N) => I s i / Istar
  let y := fun s (i : Fin N) => carriage I I₂ s i / Tstar
  have hxy (s : ℝ) (hs : 0 ≤ s) (i : Fin N) :
      HasDerivAt (fun u => x u i) (a * (y s i - x s i)) s ∧
      HasDerivAt (fun u => y u i) (β * k * Istar / 2 * (y s i - x s i)) s := by
    obtain ⟨hS, hTs⟩ := hST s hs
    change colonized I I₂ s = Tstar at hTs
    have hβS : β * S s = γ + d := by rw [hS, transmission_at_endemic hR]
    obtain ⟨dx, dy⟩ := h.neutral_frequency_derivatives hs hβS hTs hT.ne' hIp.ne' hbalance i
    refine ⟨dx, dy.congr_deriv ?_⟩
    change β * k / 2 * ((∑ j, I s j) * y s i - Istar * x s i) = _
    rw [hI s hs]
    ring
  refine ⟨hξ, fun t ht => ⟨?_, fun i => ⟨?_, ?_⟩⟩⟩
  · have hxsum : (∑ i, x t i) = 1 := by
      change (∑ i, I t i / Istar) = 1
      rw [← Finset.sum_div, hI t ht, div_self hIp.ne']
    have hysum : (∑ i, y t i) = 1 := by
      change (∑ i, carriage I I₂ t i / Tstar) = 1
      rw [← Finset.sum_div, sum_carriage, (hST t ht).2, div_self hT.ne']
    change (∑ i, (x t i + (2 * Tstar ^ 2 / Δ) * (y t i - x t i))) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hxsum, hysum]
    simp
  · have hz (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun u => z u i) 0 s := by
      obtain ⟨dx, dy⟩ := hxy s hs i
      refine (dx.add ((dy.sub dx).const_mul (2 * Tstar ^ 2 / Δ))).congr_deriv ?_
      change a * (y s i - x s i) + (2 * Tstar ^ 2 / Δ) *
        (β * k * Istar / 2 * (y s i - x s i) - a * (y s i - x s i)) = 0
      linear_combination -(y s i - x s i) * hzcoef
    exact constant_of_has_deriv_right_zero (b := t)
      (fun s hs => (hz s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hz s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  · have hH : MathlibExt.Biology.Biophysics.CompartmentKinetics.IsSolution ξ 0
        (fun u => H u i) := by
      intro s hs
      obtain ⟨dx, dy⟩ := hxy s hs i
      refine ((dx.sub dy).const_mul (Istar * Tstar / Δ)).congr_deriv ?_
      change _ = 0 - ξ * ((Istar * Tstar / Δ) * (x s i - y s i))
      dsimp only [ξ]
      ring
    rw [hH.eq_amount ht, amount_bolus]

end IsSolution

private theorem exists_tendsto_of_deriv_exp_bound {f f' : ℝ → ℝ} {C b : ℝ}
    (hb : 0 < b) (hd : ∀ s, 0 ≤ s → HasDerivAt f (f' s) s)
    (hbound : ∀ s, 0 ≤ s → |f' s| ≤ C * Real.exp (-b * s)) :
    ∃ L, Tendsto f atTop (𝓝 L) := by
  let r := fun s => (C / b) * Real.exp (-b * s)
  have hr (s : ℝ) : HasDerivAt r (-(C * Real.exp (-b * s))) s := by
    exact ((((hasDerivAt_id' s).const_mul (-b)).exp).const_mul (C / b)).congr_deriv
      (by field_simp [hb.ne'])
  -- Adding and subtracting the remaining exponential tail gives monotone bounds.
  have upper : AntitoneOn (fun s => f s + r s) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs => ((hd s hs).add (hr s)).continuousAt.continuousWithinAt)
      (fun s hs => ((hd s (interior_subset hs)).add (hr s)).hasDerivWithinAt)
      (fun s hs => sub_nonpos.mpr ((abs_le.mp (hbound s (interior_subset hs))).2))
  have lower : MonotoneOn (fun s => f s - r s) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s hs => ((hd s hs).sub (hr s)).continuousAt.continuousWithinAt)
      (fun s hs => ((hd s (interior_subset hs)).sub (hr s)).hasDerivWithinAt)
      (fun s hs => sub_nonneg.mpr ((abs_le.mp (hbound s (interior_subset hs))).1))
  have hC : 0 ≤ C := by
    simpa using (abs_nonneg (f' 0)).trans (hbound 0 le_rfl)
  let g := fun s : ℝ => f (max s 0) + r (max s 0)
  have hg : Antitone g := fun s t hst =>
    upper (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst)
  have hgB : BddBelow (range g) := by
    refine ⟨f 0 - r 0, ?_⟩
    rintro _ ⟨s, rfl⟩
    have hlow := lower (le_refl (0 : ℝ)) (le_max_right s 0) (le_max_right s 0)
    have hnonneg : 0 ≤ r (max s 0) := by dsimp [r]; positivity
    dsimp only [g]
    linarith
  have hlim := (tendsto_atTop_ciInf hg hgB).congr' (f₂ := fun s => f s + r s) (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp [g, max_eq_left hs])
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_exp_neg_mul hb).const_mul (C / b)
  refine ⟨⨅ i, g i, ?_⟩
  simpa only [sub_zero, add_sub_cancel_right] using hlim.sub hr0

namespace IsPhysicalSolution

/-- The fractions of a physical solution sum to one at every nonnegative time. -/
theorem total_eq_one (h : IsPhysicalSolution β γ d K S I I₂) {t : ℝ} (ht : 0 ≤ t) :
    S t + colonized I I₂ t = 1 :=
  h.toIsSolution.total_eq_one h.initial_total ht

/-- On the neutral endemic slice, with any initial total singles, the total single prevalence
converges to `I*`. Single, total, and double strain shares normalized by their respective
endemic totals converge to the same nonnegative frequencies, which sum to one. -/
theorem neutral_tendsto_frequencies
    (h : IsPhysicalSolution β γ d (fun _ _ => k) S I I₂) (hR : 1 < β / (γ + d))
    (hST : ∀ s, 0 ≤ s → S s = 1 / (β / (γ + d)) ∧
      colonized I I₂ s = 1 - 1 / (β / (γ + d))) :
    let Tstar := 1 - 1 / (β / (γ + d))
    let Istar := (γ + d) * Tstar / (γ + d + β * k * Tstar)
    let Dstar := Tstar - Istar
    Tendsto (fun t => ∑ i, I t i) atTop (𝓝 Istar) ∧
      ∃ z : Fin N → ℝ, (∑ i, z i) = 1 ∧ ∀ i, 0 ≤ z i ∧
        Tendsto (fun t => carriage I I₂ t i / Tstar) atTop (𝓝 (z i)) ∧
        Tendsto (fun t => I t i / Istar) atTop (𝓝 (z i)) ∧
        Tendsto (fun t => (carriage I I₂ t i - I t i) / Dstar) atTop (𝓝 (z i)) := by
  intro Tstar Istar Dstar
  let a := γ + d + β * k * Tstar
  let b := β * k * Istar / 2
  let ξ := a - b
  have hm := h.exit_pos
  have hk : 0 < k := h.factors_pos ⟨0, h.strains_pos⟩ ⟨0, h.strains_pos⟩
  have hβ : 0 < β := hm.trans ((one_lt_div hm).mp hR)
  have hT : 0 < Tstar := (endemic_equilibrium hm hR).1
  have hc : 0 < β * k := mul_pos hβ hk
  have hpos : 0 < β * k * Tstar := mul_pos hc hT
  have ha : 0 < a := by dsimp [a]; positivity
  have hI : 0 < Istar := div_pos (mul_pos hm hT) ha
  have hIl : Istar < Tstar := (div_lt_iff₀ ha).2 (by dsimp [a]; nlinarith [mul_pos hT hpos])
  have hb : 0 < b := by dsimp [b]; positivity
  have hξ : 0 < ξ := by
    have := mul_lt_mul_of_pos_left hIl hc
    dsimp [ξ, b, a]
    linarith
  have hbal : a * Istar = (γ + d) * Tstar := by
    change a * ((γ + d) * Tstar / a) = _
    field_simp
  let δ := (∑ i, I 0 i) - Istar
  have hIt (s : ℝ) (hs : 0 ≤ s) : (∑ i, I s i) = Istar + Real.exp (-a * s) * δ :=
    h.toIsSolution.neutral_single_total hm hR hk hST hs
  refine ⟨?_, ?_⟩
  · have hlim := ((tendsto_exp_neg_mul ha).mul_const δ).const_add Istar
    refine (show Tendsto (fun t => Istar + Real.exp (-a * t) * δ) atTop (𝓝 Istar) by
      simpa using hlim).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using (hIt s hs).symm
  let y := fun s (i : Fin N) => carriage I I₂ s i / Tstar
  let x := fun s (i : Fin N) => I s i / Istar
  have hySum (s : ℝ) (hs : 0 ≤ s) : (∑ i, y s i) = 1 := by
    change (∑ i, carriage I I₂ s i / Tstar) = 1
    rw [← Finset.sum_div, sum_carriage, (hST s hs).2, div_self hT.ne']
  have hyNonneg (s : ℝ) (hs : 0 ≤ s) (i : Fin N) : 0 ≤ y s i := by
    refine div_nonneg (add_nonneg (h.single_nonneg s hs i) (div_nonneg ?_ (by norm_num))) hT.le
    exact Finset.sum_nonneg fun j _ => add_nonneg (h.double_nonneg s hs i j)
      (h.double_nonneg s hs j i)
  have hyBound (s : ℝ) (hs : 0 ≤ s) (i : Fin N) : |y s i| ≤ 1 := by
    rw [abs_of_nonneg (hyNonneg s hs i), ← hySum s hs]
    exact Finset.single_le_sum (fun j _ => hyNonneg s hs j) (Finset.mem_univ i)
  let p := β * k / 2 * δ
  have hpert (i : Fin N) : ∀ s, 0 ≤ s →
      HasDerivAt (fun u => x u i) (a * (y s i - x s i)) s ∧
      HasDerivAt (fun u => y u i)
        (b * (y s i - x s i) + p * y s i * Real.exp (-a * s)) s := by
    intro s hs
    obtain ⟨hS, hTs⟩ := hST s hs
    change colonized I I₂ s = Tstar at hTs
    have hβS : β * S s = γ + d := by rw [hS, transmission_at_endemic hR]
    obtain ⟨dx, dy⟩ := h.toIsSolution.neutral_frequency_derivatives
      hs hβS hTs hT.ne' hI.ne' hbal i
    refine ⟨dx, dy.congr_deriv ?_⟩
    change β * k / 2 * ((∑ j, I s j) * y s i - Istar * x s i) = _
    rw [hIt s hs]
    dsimp only [b, p]
    ring
  have hlimits (i : Fin N) : ∃ L,
      Tendsto (fun s => y s i) atTop (𝓝 L) ∧ Tendsto (fun s => x s i) atTop (𝓝 L) := by
    let v := fun s => y s i - x s i
    let z := fun s => x s i + (a / ξ) * v s
    let w := fun s => v s * Real.exp (ξ * s)
    have hv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt v
        (-ξ * v s + p * y s i * Real.exp (-a * s)) s := by
      obtain ⟨dx, dy⟩ := hpert i s hs
      refine (dy.sub dx).congr_deriv ?_
      change _ = -(a - b) * (y s i - x s i) + p * y s i * Real.exp (-a * s)
      ring
    have hz (s : ℝ) (hs : 0 ≤ s) : HasDerivAt z
        ((a / ξ * p) * y s i * Real.exp (-a * s)) s := by
      refine ((hpert i s hs).1.add ((hv s hs).const_mul (a / ξ))).congr_deriv ?_
      change a * v s + (a / ξ) * (-ξ * v s + p * y s i * Real.exp (-a * s)) = _
      field_simp [hξ.ne']
      ring
    have hw (s : ℝ) (hs : 0 ≤ s) : HasDerivAt w (p * y s i * Real.exp (-b * s)) s := by
      refine ((hv s hs).mul (((hasDerivAt_id' s).const_mul ξ).exp)).congr_deriv ?_
      change (-ξ * v s + p * y s i * Real.exp (-a * s)) * Real.exp (ξ * s) +
        v s * (Real.exp (ξ * s) * (ξ * 1)) = _
      have he : Real.exp (-a * s) * Real.exp (ξ * s) = Real.exp (-b * s) := by
        rw [← Real.exp_add]
        congr 1
        dsimp only [ξ]
        ring
      calc
        _ = p * y s i * (Real.exp (-a * s) * Real.exp (ξ * s)) := by ring
        _ = _ := by rw [he]
    have hbound (c q s : ℝ) (hs : 0 ≤ s) :
        |c * y s i * Real.exp (-q * s)| ≤ |c| * Real.exp (-q * s) := by
      rw [abs_mul, abs_mul, Real.abs_exp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg c) (hyBound s hs i)) (Real.exp_pos _).le
    obtain ⟨L, hzlim⟩ := exists_tendsto_of_deriv_exp_bound ha hz (hbound (a / ξ * p) a)
    obtain ⟨W, hwlim⟩ := exists_tendsto_of_deriv_exp_bound hb hw (hbound p b)
    have hvlim : Tendsto v atTop (𝓝 0) := by
      have hh : Tendsto (fun s => w s * Real.exp (-ξ * s)) atTop (𝓝 0) := by
        simpa using hwlim.mul (tendsto_exp_neg_mul hξ)
      refine hh.congr fun s => ?_
      dsimp only [w]
      rw [mul_assoc, ← Real.exp_add, show ξ * s + -ξ * s = 0 by ring, Real.exp_zero, mul_one]
    have hxlim : Tendsto (fun s => x s i) atTop (𝓝 L) := by
      have hh := hzlim.sub (hvlim.const_mul (a / ξ))
      simp only [mul_zero, sub_zero] at hh
      refine hh.congr fun s => ?_
      dsimp only [z]
      ring
    refine ⟨L, ?_, hxlim⟩
    have hh := hxlim.add hvlim
    simp only [add_zero] at hh
    refine hh.congr fun s => ?_
    dsimp only [v]
    ring
  choose z hz using hlimits
  refine ⟨z, ?_, fun i => ⟨?_, (hz i).1, (hz i).2, ?_⟩⟩
  · have hsum := tendsto_finsetSum Finset.univ fun i _ => (hz i).1
    have hone : Tendsto (fun s => ∑ i, y s i) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using (hySum s hs).symm
    exact tendsto_nhds_unique hsum hone
  · refine ge_of_tendsto (hz i).1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs using hyNonneg s hs i
  · have hdiff := (((hz i).1.const_mul Tstar).sub ((hz i).2.const_mul Istar)).div_const Dstar
    have hl : (Tstar * z i - Istar * z i) / Dstar = z i := by
      have hD : Dstar ≠ 0 := (sub_pos.mpr hIl).ne'
      rw [← sub_mul]
      change Dstar * z i / Dstar = z i
      field_simp
    rw [hl] at hdiff
    refine hdiff.congr fun s => ?_
    change (Tstar * (carriage I I₂ s i / Tstar) - Istar * (I s i / Istar)) / Dstar = _
    rw [mul_comm Tstar, div_mul_cancel₀ _ hT.ne', mul_comm Istar, div_mul_cancel₀ _ hI.ne']

end IsPhysicalSolution

end Domains.Biology.Epidemiology.CoColonizationSIS
