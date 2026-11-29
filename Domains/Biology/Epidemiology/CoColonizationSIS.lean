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
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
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

## Main results

* `IsSolution.hasDerivAt_aggregate`: the two equations for `S` and `T`, independent of `K`.
* `endemic_equilibrium`: the aggregate field vanishes at `(1/R₀, 1 - 1/R₀)` for `R₀ > 1`.
* `endemic_equilibrium_iff`: this is the only aggregate equilibrium with `T ≠ 0`.
* `IsSolution.double_eq_of_stationary`: the algebraic formula for co-colonization at equilibrium.
* `IsSolution.neutral_single_total`: exact relaxation of the total singles on the endemic slice.
* `IsSolution.neutral_modes`: conservation of `z_i` and exponential decay of `H_i` on the
  endemic slice where total singles are at equilibrium.

## References

S. Madec and E. Gjini, *Predicting N-strain coexistence from co-colonization interactions:
epidemiology meets ecology and the replicator equation*, Bull. Math. Biol. 82 (2020), article 142.
Section 2, model (1); Section 3.1, equations (2)–(9). <https://doi.org/10.1007/s11538-020-00816-w>
-/

@[expose] public section

open scoped BigOperators

namespace Domains.Biology.Epidemiology.CoColonizationSIS

open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount_eq_of_ne_zero)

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
    have hratio : (γ + d) / Istar = a / Tstar := by
      apply (div_eq_div_iff hIp.ne' hT.ne').2
      exact hbalance.symm
    constructor
    · refine ((h.neutral_single_at hs hβS hTs i).div_const Istar).congr_deriv ?_
      change ((γ + d) * carriage I I₂ s i - a * I s i) / Istar =
        a * (carriage I I₂ s i / Tstar - I s i / Istar)
      rw [sub_div, ← div_mul_eq_mul_div, hratio]
      ring
    · refine ((h.neutral_carriage_at hs hβS hTs i).div_const Tstar).congr_deriv ?_
      rw [hI s hs]
      dsimp only [x, y]
      field_simp [hIp.ne', hT.ne']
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
    rw [hH.eq_amount ht, amount_eq_of_ne_zero hξ.ne']
    simp

end IsSolution

end Domains.Biology.Epidemiology.CoColonizationSIS
