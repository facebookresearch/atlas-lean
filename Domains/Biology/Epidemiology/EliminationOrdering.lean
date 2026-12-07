/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIS
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Burden and cost comparison of elimination orderings

Two areas `1, 2` with transmission potentials `R₁ > R₂ > 1` are cleared of a disease one at a time
(Chitnis, Schapira, Schindler, Penny and Smith 2018). Area `i` has a pre-elimination burden `Bᵢ` per
unit time, a burden `bᵢ` per unit time during intensified control, and needs intensified control
for a time `Tᵢ`. Strategy `A` eliminates in area 1 first, strategy `B` in area 2 first. Once
cleared, an area keeps a surveillance system that answers imported cases, arriving at its
vulnerability `Vᵢ` while the other area is still endemic, at a cost `β` per imported case and `γ`
per secondary case.

## Main definitions

* `prevalence R = 1 - 1 / R` (Eq. (1)) and `saturating m ψ R = m (1 - e^{-ψ (R - 1)})`, the
  saturating relations of prevalence, burden, vulnerability and duration (Eqs. (4), (5), (7),
  (8)); `linearVulnerability η R = η (R - 1)`, the low-transmission vulnerability (Eq. (6)).
* `orderBurden B b T σ`: the total burden when `n` areas are cleared in the order `σ`;
  `strategyA` and `strategyB`, the two orders of two areas, and `burdenA`, `burdenB`, their totals.
* `surveillanceCost S₀ β γ V T R` (Eqs. (13), (14)) and the cost difference
  `costDifference β γ R₁ R₂ V₁ V₂ T₁ T₂ = V₁ T₂ (β + γ R₁) - V₂ T₁ (β + γ R₂)` (Eq. (15)).

## Main results

* `tendsto_infected_div_nhds_prevalence`: in the SIS model with `0 < γ < β` and population size
  `N > 0`, the infected fraction of every solution with `S(0) + I(0) = N` and `I(0) > 0` tends to
  `prevalence (β / γ)`; `hasDerivAt_prevalence` and `deriv_prevalence_one` (Eqs. (2), (3)): the
  slope of the prevalence is `1 / R²` at `R ≠ 0` and `1` at `R = 1`;
  `sub_one_sub_prevalence_mem_Icc`: for `R ≥ 1`, `0 ≤ (R - 1) - p ≤ (R - 1)²`.
* `deriv_saturating_one`: the slope of `saturating m ψ` at `R = 1` is `m ψ`, so `η = V_max ψ_V`;
  for `m > 0` and `ψ > 0`, `saturating m ψ` is strictly increasing, below `m` and tends to `m`
  (`strictMono_saturating`, `saturating_lt`, `tendsto_saturating`); for `m ≥ 0` it lies below
  the linear vulnerability `(m ψ) (R - 1)` (`saturating_le_linearVulnerability`).
* `burdenA_eq`, `burdenB_eq`, `burdenB_sub_burdenA` (Eqs. (9)–(11)):
  `E_A = (b₁ + B₂) T₁ + b₂ T₂`, `E_B = (b₂ + B₁) T₂ + b₁ T₁` and `E_B - E_A = B₁ T₂ - B₂ T₁`.
* `burdenA_lt_burdenB_of_eq_duration`, `burdenA_lt_burdenB_iff_div`, `burdenA_eq_burdenB_iff_div`
  and `burdenA_le_burdenB_iff_div`: with equal durations `T > 0`, `A` has strictly lower burden
  when `B₁ > B₂`; for `B₂, T₂ > 0`, `A` has strictly lower burden iff `B₁ / B₂ > T₁ / T₂`, equal
  burden iff `B₁ / B₂ = T₁ / T₂` and weakly lower burden iff `B₁ / B₂ ≥ T₁ / T₂`.
* `orderBurden_le_of_antitone`, `orderBurden_le_forall_iff_antitone` and `exists_antitone_comp`:
  with equal durations `τ > 0`, an order of `n` areas minimizes the total burden iff it visits the
  areas in order of nonincreasing pre-elimination burden, and such an order exists.
* `burdenA_lt_burdenB_saturating_iff`, `burdenA_eq_burdenB_saturating_iff`: with saturating
  burdens and durations, `B_max, T_max, ψ_B, ψ_T > 0` and `1 < R₂ < R₁`, `A` has strictly lower
  burden iff `ψ_T > ψ_B`, and equal burden iff `ψ_T = ψ_B`.
* `costDifference_linear_eq` and `costDifference_linear_neg` (Eq. (18)): under the linear
  low-transmission model with equal durations `T`, `ΔC = η T (β + γ) (R₂ - R₁)`, negative for
  `η, T, β + γ > 0` and `R₂ < R₁`; `costDifference_linear_le` and
  `costDifference_linear_neg_of_le` (Eq. (19)): for `T₂ ≤ T₁`, `ΔC ≤ η T₂ (β + γ) (R₂ - R₁)` when
  `η, β, γ, R₂ ≥ 0` and `R₁ ≥ 1`, and `ΔC < 0` when moreover `η, T₂, β + γ > 0` and `R₂ < R₁`;
  `costDifference_prevalence_example`: with prevalence-based vulnerabilities, `β = γ = η = 1`,
  `T₁ = T₂ = 1` and `(R₁, R₂) = (6/5, 11/10)`, `ΔC = -3/20` instead of `-1/5`.
* `costDifference_saturated_eq`, `costDifference_saturated_pos` (Eq. (20)) and
  `costDifference_saturated_neg_iff` (Eqs. (21), (22)): with saturated `V₁ = V₂ = V` and equal
  durations `T`, `ΔC = V T γ (R₁ - R₂)`, positive for `V, T, γ > 0` and `R₂ < R₁`; for
  `V, γ, T₁, T₂ > 0`, `ΔC < 0` iff `R₂ > (T₂ / T₁) (R₁ - (β / γ) ((T₁ - T₂) / T₂))`;
  `costDifference_saturating_neg_iff` (Eq. (23)) for saturating vulnerabilities and durations.

## References

* N. Chitnis, A. Schapira, C. Schindler, M. A. Penny, T. A. Smith, *Mathematical analysis to
  prioritise strategies for malaria elimination*, Journal of Theoretical Biology 455 (2018),
  Sections 2–3, Eqs. (1)–(23), Tables 1–3 and Appendices B–I, doi:10.1016/j.jtbi.2018.07.007.
-/

@[expose] public section

open Real Filter Finset
open scoped Topology

namespace Domains.Biology.Epidemiology.EliminationOrdering

/-! ### Prevalence and transmission potential -/

/-- **Equilibrium prevalence.** For a transmission potential `R`, `p = 1 - 1 / R`, with the
convention `1 / 0 = 0`, so the value at `R = 0` is `1`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.1, Eq. (1). -/
noncomputable def prevalence (R : ℝ) : ℝ :=
  1 - 1 / R

/-- **The SIS equilibrium prevalence is `1 - 1 / R`.** Let `(S, I)` solve the closed-population SIS
model with transmission rate `β`, recovery rate `γ` and population size `N`, with `0 < γ < β`,
`N > 0`, `S(0) + I(0) = N` and `I(0) > 0`. Then the infected fraction `I(t) / N` tends to
`prevalence (β / γ)`, the prevalence at the transmission potential `R = β / γ`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.1, Eq. (1). -/
theorem tendsto_infected_div_nhds_prevalence {β γ N : ℝ} {S I : ℝ → ℝ}
    (h : MathlibExt.Biology.Epidemiology.SIS.IsSolution β γ N S I) (hγ : 0 < γ) (hγβ : γ < β)
    (hN : 0 < N) (hS : S 0 + I 0 = N) (hI0 : 0 < I 0) :
    Tendsto (fun t => I t / N) atTop (𝓝 (prevalence (β / γ))) := by
  have hlim := (h.tendsto_infected_endemic hγ.le hγβ hN hS hI0).div_const N
  have heq : N * (1 - γ / β) / N = prevalence (β / γ) := by
    rw [prevalence, one_div_div, mul_div_cancel_left₀ _ hN.ne']
  rwa [heq] at hlim

/-- **Slope of the prevalence.** For a transmission potential `R ≠ 0`, the prevalence
`p = 1 - 1 / R` has derivative `1 / R²` at `R`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.1, Eq. (2). -/
theorem hasDerivAt_prevalence {R : ℝ} (hR : R ≠ 0) :
    HasDerivAt prevalence (1 / R ^ 2) R := by
  have h := ((hasDerivAt_inv hR).const_sub 1)
  convert h using 1
  · funext x
    simp [prevalence]
  · simp

/-- **Unit slope at the elimination threshold.** The prevalence `p = 1 - 1 / R` has derivative
`1` at `R = 1`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.1, Eq. (3). -/
theorem deriv_prevalence_one : deriv prevalence 1 = 1 := by
  simpa using (hasDerivAt_prevalence one_ne_zero).deriv

/-- **Gap between excess transmission and prevalence.** For a transmission potential `R ≠ 0`,
`(R - 1) - p = (R - 1)² / R` for the prevalence `p = 1 - 1 / R`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.1, Eq. (1); derived: the source
states only the approximation `p ≈ R - 1` after Eq. (3). -/
theorem sub_one_sub_prevalence {R : ℝ} (hR : R ≠ 0) :
    R - 1 - prevalence R = (R - 1) ^ 2 / R := by
  rw [prevalence]
  field_simp

/-- **Prevalence is close to the excess transmission.** For a transmission potential `R ≥ 1`, the
prevalence `p = 1 - 1 / R` satisfies `0 ≤ (R - 1) - p ≤ (R - 1)²`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.1; derived: the source states only
the approximation `p ≈ R - 1` after Eq. (3). -/
theorem sub_one_sub_prevalence_mem_Icc {R : ℝ} (hR : 1 ≤ R) :
    R - 1 - prevalence R ∈ Set.Icc 0 ((R - 1) ^ 2) := by
  have hR0 : 0 < R := by linarith
  rw [sub_one_sub_prevalence hR0.ne']
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hR0]
  nlinarith [sq_nonneg (R - 1)]

/-! ### Saturating relations -/

/-- **Saturating relation.** For a maximum `m`, a saturation factor `ψ` and a transmission
potential `R`, the value `m (1 - e^{-ψ (R - 1)})`. The source takes prevalence, pre-elimination
burden, vulnerability and duration of intensified control of this form, with maxima `p_max`,
`B_max`, `V_max`, `T_max` and saturation factors `ψ_P`, `ψ_B`, `ψ_V`, `ψ_T`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Sections 2.1–2.4, Eqs. (4), (5), (7a),
(7b) and (8). -/
noncomputable def saturating (m ψ R : ℝ) : ℝ :=
  m * (1 - exp (-(ψ * (R - 1))))

/-- **A saturating relation vanishes at the threshold.** For all reals `m` and `ψ`,
`saturating m ψ 1 = 0`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.1, Eq. (4). -/
theorem saturating_one (m ψ : ℝ) : saturating m ψ 1 = 0 := by
  simp [saturating]

/-- **Slope of a saturating relation.** For reals `m`, `ψ` and `R`, the map
`R ↦ m (1 - e^{-ψ (R - 1)})` has derivative `m ψ e^{-ψ (R - 1)}` at `R`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.3, Eqs. (7a), (7b). -/
theorem hasDerivAt_saturating (m ψ R : ℝ) :
    HasDerivAt (saturating m ψ) (m * ψ * exp (-(ψ * (R - 1)))) R := by
  have h0 : HasDerivAt (fun x => ψ * (x - 1)) ψ R := by
    simpa using ((hasDerivAt_id R).sub_const 1).const_mul ψ
  have h : HasDerivAt (fun x => -(ψ * (x - 1))) (-ψ) R := h0.fun_neg
  have h2 := (h.exp.const_sub 1).const_mul m
  exact h2.congr_deriv (by ring)

/-- **Migration intensity as the slope at the threshold.** For reals `m` and `ψ`, the derivative
of `saturating m ψ` at `R = 1` is `m ψ`; for the vulnerability this is the identity
`η = V_max ψ_V` between the migration intensity and the saturation parameters.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.3, the identity after Eq. (7b). -/
theorem deriv_saturating_one (m ψ : ℝ) : deriv (saturating m ψ) 1 = m * ψ := by
  simpa using (hasDerivAt_saturating m ψ 1).deriv

/-- **A saturating relation is strictly increasing.** For `m > 0` and `ψ > 0`, the map
`R ↦ m (1 - e^{-ψ (R - 1)})` is strictly increasing.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.2, Eq. (5) (monotone burden). -/
theorem strictMono_saturating {m ψ : ℝ} (hm : 0 < m) (hψ : 0 < ψ) :
    StrictMono (saturating m ψ) := by
  intro x y hxy
  unfold saturating
  have : exp (-(ψ * (y - 1))) < exp (-(ψ * (x - 1))) :=
    exp_lt_exp.mpr (by nlinarith)
  nlinarith

/-- **A saturating relation stays below its maximum.** For `m > 0` and all reals `ψ`, `R`,
`m (1 - e^{-ψ (R - 1)}) < m`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Sections 2.1–2.4, Eqs. (4), (5), (7), (8). -/
theorem saturating_lt {m : ℝ} (hm : 0 < m) (ψ R : ℝ) : saturating m ψ R < m := by
  unfold saturating
  nlinarith [exp_pos (-(ψ * (R - 1)))]

/-- **A saturating relation is positive above the threshold.** For `m > 0`, `ψ > 0` and `R > 1`,
`0 < m (1 - e^{-ψ (R - 1)})`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Sections 2.1–2.4, Eqs. (4), (5), (7), (8). -/
theorem saturating_pos {m ψ R : ℝ} (hm : 0 < m) (hψ : 0 < ψ) (hR : 1 < R) :
    0 < saturating m ψ R := by
  simpa [saturating_one] using strictMono_saturating hm hψ hR

/-- **A saturating relation tends to its maximum.** For a real `m` and `ψ > 0`,
`m (1 - e^{-ψ (R - 1)}) → m` as `R → ∞`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Sections 2.1–2.4, Eqs. (4), (5), (7), (8). -/
theorem tendsto_saturating (m : ℝ) {ψ : ℝ} (hψ : 0 < ψ) :
    Tendsto (saturating m ψ) atTop (𝓝 m) := by
  have h1 : Tendsto (fun R : ℝ => R - 1) atTop atTop :=
    (tendsto_atTop_add_const_right _ (-1) tendsto_id).congr fun R => by simp [sub_eq_add_neg]
  have h2 :=
    ((tendsto_exp_neg_atTop_nhds_zero.comp (h1.const_mul_atTop hψ)).const_sub 1).const_mul m
  simp only [Function.comp_def, sub_zero, mul_one] at h2
  exact h2

/-- **Linear low-transmission vulnerability.** For a migration intensity `η` and the transmission
potential `R` of the source area, the vulnerability `η (R - 1)` of the receiving area.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.3, Eqs. (6a), (6b) and Table 3. -/
def linearVulnerability (η R : ℝ) : ℝ :=
  η * (R - 1)

/-- **Prevalence-based and linear vulnerabilities.** For a migration intensity `η ≥ 0` and a
transmission potential `R ≥ 1` of the source area, the prevalence-based vulnerability `η p`, with
`p = 1 - 1 / R`, satisfies `0 ≤ η (R - 1) - η p ≤ η (R - 1)²`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.3, `Vᵢ = η pⱼ`; derived: Eqs. (6a),
(6b) state only the approximation `Vᵢ ≈ η (Rⱼ - 1)`. -/
theorem linearVulnerability_sub_mem_Icc {η R : ℝ} (hη : 0 ≤ η) (hR : 1 ≤ R) :
    linearVulnerability η R - η * prevalence R ∈ Set.Icc 0 (η * (R - 1) ^ 2) := by
  obtain ⟨h0, h1⟩ := sub_one_sub_prevalence_mem_Icc hR
  rw [linearVulnerability, ← mul_sub]
  exact ⟨mul_nonneg hη h0, mul_le_mul_of_nonneg_left h1 hη⟩

/-- **A saturating vulnerability lies below its tangent.** For `m ≥ 0` and reals `ψ`, `R`,
`m (1 - e^{-ψ (R - 1)}) ≤ (m ψ) (R - 1)`, the linear vulnerability with `η = m ψ`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.3, Eqs. (6) and (7) and the
identity `η = V_max ψ_V`; derived: the source does not state this bound. -/
theorem saturating_le_linearVulnerability {m : ℝ} (hm : 0 ≤ m) (ψ R : ℝ) :
    saturating m ψ R ≤ linearVulnerability (m * ψ) R := by
  have h := add_one_le_exp (-(ψ * (R - 1)))
  unfold saturating linearVulnerability
  nlinarith

/-! ### Burden of an elimination order -/

/-- **Total burden of an elimination order.** For `n` areas with pre-elimination burdens `B i` and
burdens `b i` per unit time during intensified control, durations `T i` of intensified control, and
an order `σ` that controls area `σ 0` first, then `σ 1`, and so on, the total burden
`∑ₖ (B (σ k) ∑_{l < k} T (σ l) + b (σ k) T (σ k))`: area `σ k` has burden `B (σ k)` per unit
time until its control starts at time `∑_{l < k} T (σ l)`, burden `b (σ k)` per unit time during
its control, and none after it.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1 (the description before Eq. (9)
and the remark on many areas after Eq. (11)). -/
def orderBurden {n : ℕ} (B b T : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ k, (B (σ k) * ∑ l ∈ Iio k, T (σ l) + b (σ k) * T (σ k))

/-- **Strategy A.** The order of two areas that controls area `0` (the source's area 1) first.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 1 (strategy `A`, before Fig. 1). -/
def strategyA : Equiv.Perm (Fin 2) :=
  1

/-- **Strategy B.** The order of two areas that controls area `1` (the source's area 2) first.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 1 (strategy `B`, before Fig. 1). -/
def strategyB : Equiv.Perm (Fin 2) :=
  Equiv.swap 0 1

/-- **Total burden of strategy A.** For pre-elimination burdens `B₁, B₂`, burdens `b₁, b₂` during
intensified control and durations `T₁, T₂`, the total burden
`orderBurden ![B₁, B₂] ![b₁, b₂] ![T₁, T₂] strategyA` of the two areas under strategy A.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Eq. (9). -/
def burdenA (B₁ B₂ b₁ b₂ T₁ T₂ : ℝ) : ℝ :=
  orderBurden ![B₁, B₂] ![b₁, b₂] ![T₁, T₂] strategyA

/-- **Total burden of strategy B.** For pre-elimination burdens `B₁, B₂`, burdens `b₁, b₂` during
intensified control and durations `T₁, T₂`, the total burden
`orderBurden ![B₁, B₂] ![b₁, b₂] ![T₁, T₂] strategyB` of the two areas under strategy B.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Eq. (10). -/
def burdenB (B₁ B₂ b₁ b₂ T₁ T₂ : ℝ) : ℝ :=
  orderBurden ![B₁, B₂] ![b₁, b₂] ![T₁, T₂] strategyB

/-- **Burden of strategy A.** For reals `B₁, B₂, b₁, b₂, T₁, T₂`,
`E_A = (b₁ + B₂) T₁ + b₂ T₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Eq. (9). -/
theorem burdenA_eq (B₁ B₂ b₁ b₂ T₁ T₂ : ℝ) :
    burdenA B₁ B₂ b₁ b₂ T₁ T₂ = (b₁ + B₂) * T₁ + b₂ * T₂ := by
  have h0 : Iio (0 : Fin 2) = ∅ := by decide
  have h1 : Iio (1 : Fin 2) = {0} := by decide
  simp [burdenA, orderBurden, strategyA, Fin.sum_univ_two, h0, h1]
  ring

/-- **Burden of strategy B.** For reals `B₁, B₂, b₁, b₂, T₁, T₂`,
`E_B = (b₂ + B₁) T₂ + b₁ T₁`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Eq. (10). -/
theorem burdenB_eq (B₁ B₂ b₁ b₂ T₁ T₂ : ℝ) :
    burdenB B₁ B₂ b₁ b₂ T₁ T₂ = (b₂ + B₁) * T₂ + b₁ * T₁ := by
  have h0 : Iio (0 : Fin 2) = ∅ := by decide
  have h1 : Iio (1 : Fin 2) = {0} := by decide
  simp [burdenB, orderBurden, strategyB, Fin.sum_univ_two, h0, h1]
  ring

/-- **Health benefit of strategy A.** For reals `B₁, B₂, b₁, b₂, T₁, T₂`,
`ΔE = E_B - E_A = B₁ T₂ - B₂ T₁`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Eq. (11). -/
theorem burdenB_sub_burdenA (B₁ B₂ b₁ b₂ T₁ T₂ : ℝ) :
    burdenB B₁ B₂ b₁ b₂ T₁ T₂ - burdenA B₁ B₂ b₁ b₂ T₁ T₂ = B₁ * T₂ - B₂ * T₁ := by
  rw [burdenA_eq, burdenB_eq]
  ring

/-- **Strategy A has lower burden with equal durations.** For a duration `T > 0` of intensified
control in both areas and pre-elimination burdens `B₁ > B₂`, `E_A < E_B` for all `b₁, b₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Table 2 and Appendix B. -/
theorem burdenA_lt_burdenB_of_eq_duration {B₁ B₂ T : ℝ} (b₁ b₂ : ℝ) (hT : 0 < T)
    (hB : B₂ < B₁) : burdenA B₁ B₂ b₁ b₂ T T < burdenB B₁ B₂ b₁ b₂ T T := by
  have h := burdenB_sub_burdenA B₁ B₂ b₁ b₂ T T
  nlinarith

/-- **Burden comparison in product form.** For reals `B₁, B₂, b₁, b₂, T₁, T₂`, `E_A < E_B` iff
`B₂ T₁ < B₁ T₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Appendix C, Eq. (C.3). -/
theorem burdenA_lt_burdenB_iff (B₁ B₂ b₁ b₂ T₁ T₂ : ℝ) :
    burdenA B₁ B₂ b₁ b₂ T₁ T₂ < burdenB B₁ B₂ b₁ b₂ T₁ T₂ ↔ B₂ * T₁ < B₁ * T₂ := by
  rw [← sub_pos, burdenB_sub_burdenA, sub_pos]

/-- **Strict burden comparison.** For pre-elimination burdens with `B₂ > 0`, durations with
`T₂ > 0` and reals `B₁, b₁, b₂, T₁`, strategy A has strictly lower burden, `E_A < E_B`, iff
`T₁ / T₂ < B₁ / B₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Table 2 and Appendix C,
Eq. (C.4). -/
theorem burdenA_lt_burdenB_iff_div {B₁ B₂ T₁ T₂ : ℝ} (b₁ b₂ : ℝ) (hB₂ : 0 < B₂) (hT₂ : 0 < T₂) :
    burdenA B₁ B₂ b₁ b₂ T₁ T₂ < burdenB B₁ B₂ b₁ b₂ T₁ T₂ ↔ T₁ / T₂ < B₁ / B₂ := by
  rw [burdenA_lt_burdenB_iff, div_lt_div_iff₀ hT₂ hB₂]
  constructor <;> intro h <;> linarith

/-- **Equal burden at the critical ratio.** For pre-elimination burdens with `B₂ > 0`, durations
with `T₂ > 0` and reals `B₁, b₁, b₂, T₁`, `E_A = E_B` iff `B₁ / B₂ = T₁ / T₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Eq. (11); derived: Table 2
states only the strict comparison. -/
theorem burdenA_eq_burdenB_iff_div {B₁ B₂ T₁ T₂ : ℝ} (b₁ b₂ : ℝ) (hB₂ : 0 < B₂) (hT₂ : 0 < T₂) :
    burdenA B₁ B₂ b₁ b₂ T₁ T₂ = burdenB B₁ B₂ b₁ b₂ T₁ T₂ ↔ B₁ / B₂ = T₁ / T₂ := by
  rw [burdenA_eq, burdenB_eq, div_eq_div_iff hB₂.ne' hT₂.ne']
  constructor <;> intro h <;> linarith

/-- **Weak burden comparison.** For pre-elimination burdens with `B₂ > 0`, durations with
`T₂ > 0` and reals `B₁, b₁, b₂, T₁`, strategy A has weakly lower burden, `E_A ≤ E_B`, iff
`T₁ / T₂ ≤ B₁ / B₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1, Eq. (11); derived: Table 2
states only the strict comparison, while at `B₁ / B₂ = T₁ / T₂` the burdens are equal. -/
theorem burdenA_le_burdenB_iff_div {B₁ B₂ T₁ T₂ : ℝ} (b₁ b₂ : ℝ) (hB₂ : 0 < B₂) (hT₂ : 0 < T₂) :
    burdenA B₁ B₂ b₁ b₂ T₁ T₂ ≤ burdenB B₁ B₂ b₁ b₂ T₁ T₂ ↔ T₁ / T₂ ≤ B₁ / B₂ := by
  rw [← sub_nonneg, burdenB_sub_burdenA, sub_nonneg, div_le_div_iff₀ hT₂ hB₂]
  constructor <;> intro h <;> linarith

/-- **Burden of an order with equal durations.** For `n` areas with burdens `B i`, `b i` and a
common duration `τ`, and an order `σ`, the total burden is `τ ∑ₖ k B (σ k) + τ ∑ᵢ b i`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1 (the remark on many areas after
Eq. (11)). -/
theorem orderBurden_const {n : ℕ} (B b : Fin n → ℝ) (τ : ℝ) (σ : Equiv.Perm (Fin n)) :
    orderBurden B b (fun _ => τ) σ = τ * ∑ k : Fin n, (k : ℝ) * B (σ k) + τ * ∑ i, b i := by
  have hb : ∑ k, b (σ k) * τ = ∑ i, b i * τ := Equiv.sum_comp σ (fun i => b i * τ)
  simp only [orderBurden, sum_const, Fin.card_Iio, nsmul_eq_mul, sum_add_distrib, hb, mul_sum]
  congr 1
  · exact sum_congr rfl fun k _ => by ring
  · exact sum_congr rfl fun i _ => by ring

/-- **Decreasing-burden orders minimize the burden.** For `n` areas with burdens `B i`, `b i`, a
common duration `τ ≥ 0`, and an order `σ` along which `B ∘ σ` is antitone, the total burden of `σ`
is at most that of every order `σ'`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1 (the remark on many areas after
Eq. (11)). -/
theorem orderBurden_le_of_antitone {n : ℕ} {B : Fin n → ℝ} (b : Fin n → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    {σ : Equiv.Perm (Fin n)} (hσ : Antitone (B ∘ σ)) (σ' : Equiv.Perm (Fin n)) :
    orderBurden B b (fun _ => τ) σ ≤ orderBurden B b (fun _ => τ) σ' := by
  rw [orderBurden_const, orderBurden_const]
  have hmono : Monotone fun k : Fin n => (k : ℝ) := fun i j hij => by
    simp only
    exact_mod_cast Fin.le_iff_val_le_val.mp hij
  have h := (hmono.antivary hσ).sum_smul_le_sum_smul_comp_perm (σ := σ'.trans σ.symm)
  simp only [smul_eq_mul, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] at h
  nlinarith

/-- **Only decreasing-burden orders minimize the burden.** For `n` areas with burdens `B i`,
`b i`, a common duration `τ > 0`, and an order `σ`, the total burden of `σ` is at most that of
every order iff `B ∘ σ` is antitone, that is, iff `σ` visits the areas in order of nonincreasing
pre-elimination burden.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1 (the remark on many areas after
Eq. (11)); derived: the source states only that the decreasing order minimizes the burden. -/
theorem orderBurden_le_forall_iff_antitone {n : ℕ} (B b : Fin n → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (σ : Equiv.Perm (Fin n)) :
    (∀ σ' : Equiv.Perm (Fin n), orderBurden B b (fun _ => τ) σ ≤ orderBurden B b (fun _ => τ) σ')
      ↔ Antitone (B ∘ σ) := by
  refine ⟨fun hmin => ?_, fun hσ => orderBurden_le_of_antitone b hτ.le hσ⟩
  by_contra hnot
  simp only [Antitone, not_forall, not_le, exists_prop] at hnot
  obtain ⟨i, j, hij, hlt⟩ := hnot
  have hne : i ≠ j := by
    rintro rfl
    exact lt_irrefl _ hlt
  have hij' : i < j := lt_of_le_of_ne hij hne
  have key := hmin (σ * Equiv.swap i j)
  rw [orderBurden_const, orderBurden_const] at key
  have hre : ∑ k : Fin n, (k : ℝ) * B ((σ * Equiv.swap i j) k) =
      ∑ k : Fin n, ((Equiv.swap i j k : Fin n) : ℝ) * B (σ k) := by
    rw [← Equiv.sum_comp (Equiv.swap i j)]
    simp [Equiv.Perm.mul_apply]
  have hdiff : ∑ k : Fin n, ((Equiv.swap i j k : Fin n) : ℝ) * B (σ k) -
      ∑ k : Fin n, (k : ℝ) * B (σ k) = ((j : ℝ) - i) * (B (σ i) - B (σ j)) := by
    rw [← sum_sub_distrib, Fintype.sum_eq_add i j hne]
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      ring
    · intro k hk
      rw [Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
      ring
  have hji : (0 : ℝ) < (j : ℝ) - i := by
    have : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.mp hij'
    linarith
  have hB : B (σ i) - B (σ j) < 0 := by
    simp only [Function.comp_apply] at hlt
    linarith
  rw [hre] at key
  nlinarith [mul_neg_of_pos_of_neg hji hB]

/-- **A decreasing-burden order exists.** For `n` areas with pre-elimination burdens `B i`, some
order `σ` makes `B ∘ σ` antitone.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1 (the remark on many areas after
Eq. (11)). -/
theorem exists_antitone_comp {n : ℕ} (B : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (B ∘ σ) :=
  ⟨Tuple.sortDesc B, Tuple.antitone_sortDesc B⟩

/-! ### Saturating burden and duration -/

-- Secant slopes of `t ↦ t ^ r` (`r > 1`) give the comparison of saturating ratios: for
-- `0 < y < x` and `0 < ψ < φ`, `(1 - e^{-φ x}) (1 - e^{-ψ y}) < (1 - e^{-ψ x}) (1 - e^{-φ y})`.
private theorem one_sub_exp_mul_lt {x y ψ φ : ℝ} (hy : 0 < y) (hyx : y < x) (hψ : 0 < ψ)
    (hψφ : ψ < φ) :
    (1 - exp (-(φ * x))) * (1 - exp (-(ψ * y))) <
      (1 - exp (-(ψ * x))) * (1 - exp (-(φ * y))) := by
  set r := x / y with hr
  have hr1 : 1 < r := by rw [hr, one_lt_div hy]; exact hyx
  set u := exp (-(φ * y))
  set v := exp (-(ψ * y))
  have hu0 : 0 < u := exp_pos _
  have huv : u < v := exp_lt_exp.mpr (by nlinarith)
  have hv1 : v < 1 := exp_lt_one_iff.mpr (by nlinarith)
  have hpow : ∀ c : ℝ, exp (-(c * y)) ^ r = exp (-(c * x)) := fun c => by
    rw [rpow_def_of_pos (exp_pos _), log_exp, hr]
    congr 1
    field_simp
  have hsec := (strictConvexOn_rpow hr1).secant_strict_mono (a := 1) (x := u) (y := v)
    (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hu0.le) (Set.mem_Ici.mpr (hu0.trans huv).le)
    (by linarith) (by linarith) huv
  simp only [one_rpow] at hsec
  rw [hpow φ, hpow ψ] at hsec
  have e1 : (exp (-(φ * x)) - 1) / (u - 1) = (1 - exp (-(φ * x))) / (1 - u) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  have e2 : (exp (-(ψ * x)) - 1) / (v - 1) = (1 - exp (-(ψ * x))) / (1 - v) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [e1, e2, div_lt_div_iff₀ (by linarith) (by linarith)] at hsec
  exact hsec

/-- **Saturating burden comparison (strict).** Let `Bᵢ = B_max (1 - e^{-ψ_B (Rᵢ - 1)})` and
`Tᵢ = T_max (1 - e^{-ψ_T (Rᵢ - 1)})` with `B_max, T_max, ψ_B, ψ_T > 0` and `1 < R₂ < R₁`. Then
for all `b₁, b₂`, strategy A has strictly lower burden, `E_A < E_B`, iff `ψ_B < ψ_T`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1 and Appendix D. -/
theorem burdenA_lt_burdenB_saturating_iff {Bmax Tmax ψB ψT R₁ R₂ : ℝ} (b₁ b₂ : ℝ)
    (hB : 0 < Bmax) (hT : 0 < Tmax) (hψB : 0 < ψB) (hψT : 0 < ψT) (hR₂ : 1 < R₂)
    (hR : R₂ < R₁) :
    burdenA (saturating Bmax ψB R₁) (saturating Bmax ψB R₂) b₁ b₂ (saturating Tmax ψT R₁)
        (saturating Tmax ψT R₂) <
      burdenB (saturating Bmax ψB R₁) (saturating Bmax ψB R₂) b₁ b₂ (saturating Tmax ψT R₁)
        (saturating Tmax ψT R₂) ↔ ψB < ψT := by
  rw [burdenA_lt_burdenB_iff]
  simp only [saturating]
  have hBT : 0 < Bmax * Tmax := mul_pos hB hT
  have hy : 0 < R₂ - 1 := by linarith
  have hyx : R₂ - 1 < R₁ - 1 := by linarith
  constructor
  · intro h
    by_contra hle
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · have key := mul_lt_mul_of_pos_left (one_sub_exp_mul_lt hy hyx hψT hlt) hBT
      nlinarith
    · subst heq
      nlinarith
  · intro hlt
    have key := mul_lt_mul_of_pos_left (one_sub_exp_mul_lt hy hyx hψB hlt) hBT
    nlinarith

/-- **Saturating burden comparison (equality).** Let `Bᵢ = B_max (1 - e^{-ψ_B (Rᵢ - 1)})` and
`Tᵢ = T_max (1 - e^{-ψ_T (Rᵢ - 1)})` with `B_max, T_max, ψ_B, ψ_T > 0` and `1 < R₂ < R₁`. Then
for all `b₁, b₂`, the two strategies have equal burden, `E_A = E_B`, iff `ψ_B = ψ_T`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.1 and Appendix D. -/
theorem burdenA_eq_burdenB_saturating_iff {Bmax Tmax ψB ψT R₁ R₂ : ℝ} (b₁ b₂ : ℝ)
    (hB : 0 < Bmax) (hT : 0 < Tmax) (hψB : 0 < ψB) (hψT : 0 < ψT) (hR₂ : 1 < R₂)
    (hR : R₂ < R₁) :
    burdenA (saturating Bmax ψB R₁) (saturating Bmax ψB R₂) b₁ b₂ (saturating Tmax ψT R₁)
        (saturating Tmax ψT R₂) =
      burdenB (saturating Bmax ψB R₁) (saturating Bmax ψB R₂) b₁ b₂ (saturating Tmax ψT R₁)
        (saturating Tmax ψT R₂) ↔ ψB = ψT := by
  rw [burdenA_eq, burdenB_eq]
  simp only [saturating]
  have hBT : 0 < Bmax * Tmax := mul_pos hB hT
  have hy : 0 < R₂ - 1 := by linarith
  have hyx : R₂ - 1 < R₁ - 1 := by linarith
  constructor
  · intro h
    rcases lt_trichotomy ψB ψT with hlt | heq | hgt
    · have key := mul_lt_mul_of_pos_left (one_sub_exp_mul_lt hy hyx hψB hlt) hBT
      nlinarith
    · exact heq
    · have key := mul_lt_mul_of_pos_left (one_sub_exp_mul_lt hy hyx hψT hgt) hBT
      nlinarith
  · rintro rfl
    ring

/-! ### Surveillance costs -/

/-- **Surveillance cost.** For a fixed cost `S₀`, costs `β` per imported case and `γ` per secondary
case, and an area receiving imported infections at rate `V` for a time `T` while its transmission
potential is `R`, the cost `S₀ + β (V T) + γ (V T R)` of `V T` imported cases and their `V T R`
secondary cases.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2, Eqs. (13), (14). -/
def surveillanceCost (S₀ β γ V T R : ℝ) : ℝ :=
  S₀ + β * (V * T) + γ * (V * T * R)

/-- **Cost difference of strategy A over strategy B.** For costs `β` per imported case and `γ` per
secondary case, transmission potentials `R₁, R₂`, vulnerabilities `V₁, V₂` and durations `T₁, T₂`,
`ΔC = V₁ T₂ (β + γ R₁) - V₂ T₁ (β + γ R₂)`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2, Eq. (15). -/
def costDifference (β γ R₁ R₂ V₁ V₂ T₁ T₂ : ℝ) : ℝ :=
  V₁ * T₂ * (β + γ * R₁) - V₂ * T₁ * (β + γ * R₂)

/-- **The cost difference is the difference of total costs.** For a cost `K` of intensified
control common to both strategies, a fixed surveillance cost `S₀` and reals
`β, γ, R₁, R₂, V₁, V₂, T₁, T₂`, the total cost `K + S_A` of strategy A, with
`S_A = surveillanceCost S₀ β γ V₁ T₂ R₁`, minus the total cost `K + S_B` of strategy B, with
`S_B = surveillanceCost S₀ β γ V₂ T₁ R₂`, equals `costDifference β γ R₁ R₂ V₁ V₂ T₁ T₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2, Eqs. (12)–(15). -/
theorem sub_surveillanceCost (K S₀ β γ R₁ R₂ V₁ V₂ T₁ T₂ : ℝ) :
    K + surveillanceCost S₀ β γ V₁ T₂ R₁ - (K + surveillanceCost S₀ β γ V₂ T₁ R₂) =
      costDifference β γ R₁ R₂ V₁ V₂ T₁ T₂ := by
  simp only [surveillanceCost, costDifference]
  ring

/-- **Condition for strategy A to save costs.** For reals `β, γ, R₁, R₂, V₁, V₂, T₁, T₂`,
`ΔC < 0` iff `V₁ T₂ (β + γ R₁) < V₂ T₁ (β + γ R₂)`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2, Eqs. (16), (17). -/
theorem costDifference_neg_iff (β γ R₁ R₂ V₁ V₂ T₁ T₂ : ℝ) :
    costDifference β γ R₁ R₂ V₁ V₂ T₁ T₂ < 0 ↔
      V₁ * T₂ * (β + γ * R₁) < V₂ * T₁ * (β + γ * R₂) := by
  rw [costDifference, sub_neg]

/-- **Low transmission, equal durations.** For reals `β, γ, η, R₁, R₂, T`, with vulnerabilities
`V₁ = η (R₂ - 1)` and `V₂ = η (R₁ - 1)` and durations `T₁ = T₂ = T`,
`ΔC = η T (β + γ) (R₂ - R₁)`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.1, Eq. (18) and Appendix E. -/
theorem costDifference_linear_eq (β γ η R₁ R₂ T : ℝ) :
    costDifference β γ R₁ R₂ (linearVulnerability η R₂) (linearVulnerability η R₁) T T =
      η * T * (β + γ) * (R₂ - R₁) := by
  simp only [costDifference, linearVulnerability]
  ring

/-- **Low transmission, equal durations: strategy A saves costs.** For `η > 0`, `T > 0`,
`β + γ > 0` and `R₂ < R₁`, with `V₁ = η (R₂ - 1)`, `V₂ = η (R₁ - 1)` and `T₁ = T₂ = T`,
`ΔC < 0`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.1, Eq. (18), Table 3 and
Appendix E. -/
theorem costDifference_linear_neg {β γ η R₁ R₂ T : ℝ} (hη : 0 < η) (hT : 0 < T)
    (hβγ : 0 < β + γ) (hR : R₂ < R₁) :
    costDifference β γ R₁ R₂ (linearVulnerability η R₂) (linearVulnerability η R₁) T T < 0 := by
  rw [costDifference_linear_eq]
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **Low transmission, general durations.** For reals `β, γ, η, R₁, R₂, T₁, T₂`, with
`V₁ = η (R₂ - 1)` and `V₂ = η (R₁ - 1)`,
`ΔC = η T₂ (β + γ) (R₂ - R₁) - η (R₁ - 1) (T₁ - T₂) (β + γ R₂)`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.1, Eq. (19) and Appendix F,
Eq. (F.4). -/
theorem costDifference_linear_eq_sub (β γ η R₁ R₂ T₁ T₂ : ℝ) :
    costDifference β γ R₁ R₂ (linearVulnerability η R₂) (linearVulnerability η R₁) T₁ T₂ =
      η * T₂ * (β + γ) * (R₂ - R₁) - η * (R₁ - 1) * (T₁ - T₂) * (β + γ * R₂) := by
  simp only [costDifference, linearVulnerability]
  ring

/-- **Low transmission, longer control in area 1: below the equal-duration value.** For `η ≥ 0`,
`T₂ ≤ T₁`, `R₁ ≥ 1`, `R₂ ≥ 0`, `β ≥ 0` and `γ ≥ 0`, with `V₁ = η (R₂ - 1)` and
`V₂ = η (R₁ - 1)`, `ΔC ≤ η T₂ (β + γ) (R₂ - R₁)`, the value for equal durations `T₂`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.1 and Appendix F; derived: the
source says only that Eq. (19) is "even more strongly negative" than the equal-duration case. -/
theorem costDifference_linear_le {β γ η R₁ R₂ T₁ T₂ : ℝ} (hη : 0 ≤ η) (hT : T₂ ≤ T₁)
    (hR₁ : 1 ≤ R₁) (hR₂ : 0 ≤ R₂) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    costDifference β γ R₁ R₂ (linearVulnerability η R₂) (linearVulnerability η R₁) T₁ T₂ ≤
      η * T₂ * (β + γ) * (R₂ - R₁) := by
  rw [costDifference_linear_eq_sub]
  have : 0 ≤ η * (R₁ - 1) * (T₁ - T₂) * (β + γ * R₂) := by
    have h1 : 0 ≤ R₁ - 1 := by linarith
    have h2 : 0 ≤ T₁ - T₂ := by linarith
    have h3 : 0 ≤ β + γ * R₂ := by positivity
    positivity
  linarith

/-- **Low transmission, longer control in area 1: strategy A saves costs.** For `η > 0`,
`0 < T₂ ≤ T₁`, `β ≥ 0`, `γ ≥ 0`, `β + γ > 0` and `0 ≤ R₂ < R₁` with `R₁ ≥ 1`, with
`V₁ = η (R₂ - 1)` and `V₂ = η (R₁ - 1)`, `ΔC < 0`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.1, Eq. (19), Table 3 and
Appendix F. -/
theorem costDifference_linear_neg_of_le {β γ η R₁ R₂ T₁ T₂ : ℝ} (hη : 0 < η) (hT₂ : 0 < T₂)
    (hT : T₂ ≤ T₁) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hβγ : 0 < β + γ) (hR₂ : 0 ≤ R₂) (hR : R₂ < R₁)
    (hR₁ : 1 ≤ R₁) :
    costDifference β γ R₁ R₂ (linearVulnerability η R₂) (linearVulnerability η R₁) T₁ T₂ < 0 := by
  refine (costDifference_linear_le hη.le hT hR₁ hR₂ hβ hγ).trans_lt ?_
  exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

/-- **Prevalence-based vulnerabilities break the low-transmission identity.** For `β = γ = η = 1`,
`T₁ = T₂ = 1`, `R₁ = 6/5`, `R₂ = 11/10` and the vulnerabilities `V₁ = 1 - 1 / R₂`,
`V₂ = 1 - 1 / R₁` (the prevalence of the other area), `ΔC = -3/20`, while
`η T (β + γ) (R₂ - R₁) = -1/5`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 2.3, `Vᵢ = η pⱼ`, and Section 3.2.1,
Eq. (18); derived: the source does not give this example. -/
theorem costDifference_prevalence_example :
    costDifference 1 1 (6 / 5) (11 / 10) (prevalence (11 / 10)) (prevalence (6 / 5)) 1 1 =
        -3 / 20 ∧ (1 : ℝ) * 1 * (1 + 1) * (11 / 10 - 6 / 5) = -1 / 5 := by
  constructor <;> norm_num [costDifference, prevalence]

/-- **High transmission, equal durations.** For reals `β, γ, R₁, R₂, V, T`, with saturated
vulnerabilities `V₁ = V₂ = V` and durations `T₁ = T₂ = T`, `ΔC = V T γ (R₁ - R₂)`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.2, Eq. (20) and Appendix G. -/
theorem costDifference_saturated_eq (β γ R₁ R₂ V T : ℝ) :
    costDifference β γ R₁ R₂ V V T T = V * T * γ * (R₁ - R₂) := by
  simp only [costDifference]
  ring

/-- **High transmission, equal durations: strategy B saves costs.** For `V > 0`, `T > 0`, `γ > 0`
and `R₂ < R₁`, with `V₁ = V₂ = V` and `T₁ = T₂ = T`, `ΔC > 0`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.2, Eq. (20), Table 3 and
Appendix G. -/
theorem costDifference_saturated_pos {β γ R₁ R₂ V T : ℝ} (hV : 0 < V) (hT : 0 < T) (hγ : 0 < γ)
    (hR : R₂ < R₁) : 0 < costDifference β γ R₁ R₂ V V T T := by
  rw [costDifference_saturated_eq]
  exact mul_pos (by positivity) (by linarith)

/-- **High transmission, general durations.** For reals `β, γ, R₁, R₂, V, T₁, T₂`, with
`V₁ = V₂ = V`, `ΔC = V β (T₂ - T₁) + V γ (T₂ R₁ - T₁ R₂)`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.2, Eq. (21) and Appendix H,
Eq. (H.2). -/
theorem costDifference_saturated_eq_add (β γ R₁ R₂ V T₁ T₂ : ℝ) :
    costDifference β γ R₁ R₂ V V T₁ T₂ = V * β * (T₂ - T₁) + V * γ * (T₂ * R₁ - T₁ * R₂) := by
  simp only [costDifference]
  ring

/-- **High transmission, general durations: the threshold on `R₂`.** For `V > 0`, `γ > 0`,
`T₁ > 0`, `T₂ > 0` and reals `β, R₁, R₂`, with `V₁ = V₂ = V`, `ΔC < 0` iff
`R₂ > (T₂ / T₁) (R₁ - (β / γ) ((T₁ - T₂) / T₂))`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.2, Eq. (22) and Appendix H,
Eq. (H.3). -/
theorem costDifference_saturated_neg_iff {β γ R₁ R₂ V T₁ T₂ : ℝ} (hV : 0 < V) (hγ : 0 < γ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    costDifference β γ R₁ R₂ V V T₁ T₂ < 0 ↔ T₂ / T₁ * (R₁ - β / γ * ((T₁ - T₂) / T₂)) < R₂ := by
  have hrw : T₂ / T₁ * (R₁ - β / γ * ((T₁ - T₂) / T₂)) =
      (γ * T₂ * R₁ - β * (T₁ - T₂)) / (γ * T₁) := by
    field_simp
  rw [hrw, div_lt_iff₀ (by positivity), costDifference_saturated_eq_add]
  constructor
  · intro h
    have hX : β * (T₂ - T₁) + γ * (T₂ * R₁ - T₁ * R₂) < 0 := by
      by_contra hX
      have := mul_nonneg hV.le (not_lt.mp hX)
      linarith
    linarith
  · intro h
    have hX : β * (T₂ - T₁) + γ * (T₂ * R₁ - T₁ * R₂) < 0 := by linarith
    nlinarith [mul_neg_of_pos_of_neg hV hX]

/-- **Saturating vulnerabilities and durations.** Let `Vᵢ = V_max (1 - e^{-ψ_V (Rⱼ - 1)})` with
`j ≠ i` and `Tᵢ = T_max (1 - e^{-ψ_T (Rᵢ - 1)})` for `V_max, T_max, ψ_V, ψ_T > 0`, `R₂ > 1`,
and reals `R₁`, `β`, `γ` with `β + γ R₁ > 0`. Then `ΔC < 0` iff
`(1 - e^{-ψ_V (R₁ - 1)}) (1 - e^{-ψ_T (R₁ - 1)}) (β + γ R₂)` divided by
`(1 - e^{-ψ_V (R₂ - 1)}) (1 - e^{-ψ_T (R₂ - 1)}) (β + γ R₁)` exceeds `1`.

Source: Chitnis et al., J. Theor. Biol. 455 (2018), Section 3.2.4, Eq. (23) and Appendix I. -/
theorem costDifference_saturating_neg_iff {β γ Vmax Tmax ψV ψT R₁ R₂ : ℝ} (hV : 0 < Vmax)
    (hT : 0 < Tmax) (hψV : 0 < ψV) (hψT : 0 < ψT) (hR₂ : 1 < R₂) (hβγ : 0 < β + γ * R₁) :
    costDifference β γ R₁ R₂ (saturating Vmax ψV R₂) (saturating Vmax ψV R₁)
        (saturating Tmax ψT R₁) (saturating Tmax ψT R₂) < 0 ↔
      1 < (1 - exp (-(ψV * (R₁ - 1)))) * (1 - exp (-(ψT * (R₁ - 1)))) * (β + γ * R₂) /
        ((1 - exp (-(ψV * (R₂ - 1)))) * (1 - exp (-(ψT * (R₂ - 1)))) * (β + γ * R₁)) := by
  have hv : 0 < 1 - exp (-(ψV * (R₂ - 1))) := by
    have := saturating_pos one_pos hψV hR₂; simpa [saturating] using this
  have ht : 0 < 1 - exp (-(ψT * (R₂ - 1))) := by
    have := saturating_pos one_pos hψT hR₂; simpa [saturating] using this
  rw [one_lt_div (by positivity), costDifference_neg_iff]
  simp only [saturating]
  have hVT : 0 < Vmax * Tmax := mul_pos hV hT
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

end Domains.Biology.Epidemiology.EliminationOrdering
