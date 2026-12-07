/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.LevinsNetwork
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact

/-!
# Multigroup SIS dynamics under proportionate mixing

A population is split into groups `i ∈ ι` with population fractions `q i > 0` and reproduction
numbers `R i > 0`, proportional to the groups' contact rates. Contacts mix in proportion to contact
rates: a contact is with an individual of group `j` with probability
`w_j = q_j R_j / ∑_k q_k R_k`, so a contact is with an infectious individual with probability
`Λ = ∑_j w_j I_j`, and the infected fractions follow the SIS dynamics
`I_i' = γ (R_i Λ (1 - I_i) - I_i)` with recovery rate `γ > 0` (`IsSolution`). The net
reproduction number is `R_net = ∑_i q_i R_i² / ∑_i q_i R_i` (`netReproductionNumber`).

## Main results

* `exp_bound_of_netReproductionNumber_lt_one`: if `R_net < 1`, every solution starting in
  `[0, 1]^ι` decays exponentially to the disease-free state, at the rate `γ (1 - R_net)`.
* `eq_endemicPrevalence_of_field_eq_zero`: every equilibrium in `[0, 1]^ι` is `0` or the
  endemic prevalences `endemicPrevalence`, `I_i = R_i Λ / (1 + R_i Λ)` for the unique `Λ ∈ (0, 1)`
  with `∑_j w_j R_j / (1 + R_j Λ) = 1` when `R_net > 1`, and `0` otherwise.
* `tendsto_endemicPrevalence`: if `R_net > 1`, every solution starting in `[0, 1]^ι` other than
  `0` converges to the endemic prevalences.
* `continuousOn_endemicForce`: the endemic force of infection depends continuously on the
  population fractions.

## Implementation notes

* That the endemic prevalences are an equilibrium is the undocumented `field_endemicPrevalence`.
* Proportionate mixing makes the contact matrix `γ R_i w_j` of rank one, so the network Levins
  model of `MathlibExt.Biology.Ecology.LevinsNetwork` with that matrix and extinction rates `γ`
  is this model (`field_eq_levinsField`); its forward invariance of the box `[0, 1]^ι` is reused.
* Die-out: along a solution, `Λ' ≤ γ (R_net - 1) Λ`, since `∑_j w_j R_j = R_net`; then each
  `I_i` is driven by the exponentially small `Λ`.
* Convergence to the endemic equilibrium `I*` is the argument of Lajmanovich and Yorke with the
  ratios `r_i = I_i / I*_i`: at an index where `r_i` is largest and above `1`, `r_i` decreases at a
  rate at least proportional to `r_i - 1`, and at an index where `r_i` is smallest and below `1`, it
  increases at a rate at least proportional to `1 - r_i`. The comparison principle
  `image_le_of_liminf_slope_right_lt_deriv_boundary'`, applied to the maximum and to the minimum
  of the ratios, whose right Dini derivatives are bounded by those of the extreme indices, gives
  exponential convergence of every ratio to `1`, once every group is infected, which happens at
  every positive time.

## References

* A. Lajmanovich and J. A. Yorke, "A deterministic model for gonorrhea in a nonhomogeneous
  population", Math. Biosci. 28 (1976), 221–236.
* H. W. Hethcote and J. A. Yorke, Gonorrhea Transmission Dynamics and Control, Lecture Notes in
  Biomathematics 56, Springer, 1984, §4.3 (proportionate mixing).
* D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of
  sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670,
  Eqs. (9)–(10) and Section A of S1 Text (two groups).
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Domains.Biology.Epidemiology.ProportionateMixingSIS

open MathlibExt.Biology.Ecology

variable {ι : Type*} [Fintype ι]

/-! ### The model -/

-- The probability `w_j = q_j R_j / ∑_k q_k R_k` that a contact is with an individual of group `j`.
noncomputable def contactWeight (q R : ι → ℝ) (j : ι) : ℝ :=
  q j * R j / ∑ k, q k * R k

/-- **Net reproduction number under proportionate mixing.** For population fractions `q` and
reproduction numbers `R` of the groups, `R_net = ∑_i q_i R_i² / ∑_i q_i R_i`.

Source: introduced here, for the net reproduction number of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eq. (10), which is stated there for
two groups with fractions `f` and `1 - f`. -/
noncomputable def netReproductionNumber (q R : ι → ℝ) : ℝ :=
  (∑ i, q i * R i ^ 2) / ∑ i, q i * R i

-- The probability `Λ = ∑_j w_j I_j` that a contact is with an infectious individual.
noncomputable def forceOfInfection (q R I : ι → ℝ) : ℝ :=
  ∑ j, contactWeight q R j * I j

-- The vector field `I_i' = γ (R_i Λ (1 - I_i) - I_i)`.
noncomputable def field (γ : ℝ) (q R I : ι → ℝ) : ι → ℝ :=
  fun i => γ * (R i * forceOfInfection q R I * (1 - I i) - I i)

/-- **SIS dynamics under proportionate mixing.** For recovery rate `γ`, population fractions `q`
and reproduction numbers `R` of the groups, `I : ℝ → ι → ℝ` solves
`I_i' = γ (R_i Λ (1 - I_i) - I_i)` with `Λ = ∑_j w_j I_j` and `w_j = q_j R_j / ∑_k q_k R_k`,
with a derivative at every `t ≥ 0`.

Source: introduced here, for the two-strategy contagion dynamics of D. B. Cooney, D. H. Morris,
S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and
costly contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, Eqs. (9a)–(9b), which are stated
there for two groups with fractions `f` and `1 - f`. -/
def IsSolution (γ : ℝ) (q R : ι → ℝ) (I : ℝ → ι → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt I (field γ q R (I t)) t

-- The endemic force of infection: the largest `Λ ∈ [0, 1]` with `∑_j w_j R_j / (1 + R_j Λ) ≥ 1`,
-- and `0` if there is none.
noncomputable def endemicForce (q R : ι → ℝ) : ℝ :=
  sSup {Λ ∈ Icc (0 : ℝ) 1 | 1 ≤ ∑ j, contactWeight q R j * R j / (1 + R j * Λ)}

/-- **Endemic prevalences under proportionate mixing.** `I*_i = R_i Λ / (1 + R_i Λ)`, where `Λ` is
the unique number in `(0, 1)` with `∑_j w_j R_j / (1 + R_j Λ) = 1` when the net reproduction
number exceeds `1`, and `Λ = 0`, the disease-free state, otherwise.

Source: introduced here, for the endemic equilibrium of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, after Eq. (10), which is stated there for
two groups. -/
noncomputable def endemicPrevalence (q R : ι → ℝ) (i : ι) : ℝ :=
  R i * endemicForce q R / (1 + R i * endemicForce q R)

/-! ### Weights -/

section Weights

variable {q R : ι → ℝ}

private theorem sum_pos' [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) :
    0 < ∑ k, q k * R k :=
  Finset.sum_pos (fun k _ => mul_pos (hq k) (hR k)) Finset.univ_nonempty

-- The contact weights are positive.
theorem contactWeight_pos [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) (j : ι) :
    0 < contactWeight q R j :=
  div_pos (mul_pos (hq j) (hR j)) (sum_pos' hq hR)

-- The contact weights sum to `1`.
theorem sum_contactWeight [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) :
    ∑ j, contactWeight q R j = 1 := by
  simp only [contactWeight, ← Finset.sum_div]
  exact div_self (sum_pos' hq hR).ne'

-- `∑_j w_j R_j = R_net`.
theorem sum_contactWeight_mul (q R : ι → ℝ) :
    ∑ j, contactWeight q R j * R j = netReproductionNumber q R := by
  simp only [contactWeight, netReproductionNumber, div_mul_eq_mul_div, ← Finset.sum_div, pow_two,
    mul_assoc]

-- The net reproduction number is positive.
theorem netReproductionNumber_pos [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) :
    0 < netReproductionNumber q R :=
  div_pos (Finset.sum_pos (fun k _ => mul_pos (hq k) (pow_pos (hR k) 2)) Finset.univ_nonempty)
    (sum_pos' hq hR)

-- The force of infection of nonnegative prevalences is nonnegative.
theorem forceOfInfection_nonneg [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    {I : ι → ℝ} (hI : ∀ i, 0 ≤ I i) : 0 ≤ forceOfInfection q R I :=
  Finset.sum_nonneg fun j _ => mul_nonneg (contactWeight_pos hq hR j).le (hI j)

end Weights

/-! ### The endemic equilibrium -/

section Equilibrium

variable {q R : ι → ℝ}

-- `h(Λ) = ∑_j w_j R_j / (1 + R_j Λ)`, strictly decreasing on `[0, ∞)`, with `h(0) = R_net`.
noncomputable def ratioSum (q R : ι → ℝ) (Λ : ℝ) : ℝ :=
  ∑ j, contactWeight q R j * R j / (1 + R j * Λ)

-- `h(0) = R_net`.
theorem ratioSum_zero (q R : ι → ℝ) : ratioSum q R 0 = netReproductionNumber q R := by
  simp [ratioSum, sum_contactWeight_mul]

-- `h` decreases strictly on `[0, ∞)`.
theorem ratioSum_strictAntiOn [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) :
    StrictAntiOn (ratioSum q R) (Ici 0) := by
  intro a ha b hb hab
  simp only [mem_Ici] at ha hb
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
  have hw := mul_pos (contactWeight_pos hq hR j) (hR j)
  exact div_lt_div_of_pos_left hw (by nlinarith [hR j]) (by nlinarith [hR j])

-- `h(1) < 1`.
theorem ratioSum_one_lt [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) :
    ratioSum q R 1 < 1 := by
  calc ratioSum q R 1 < ∑ j, contactWeight q R j := by
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ?_
        have hw := contactWeight_pos hq hR j
        rw [mul_one, div_lt_iff₀ (by linarith [hR j])]
        nlinarith [hR j]
    _ = 1 := sum_contactWeight hq hR

-- `h` is continuous on `[0, ∞)`.
theorem continuousOn_ratioSum (hR : ∀ i, 0 < R i) :
    ContinuousOn (ratioSum q R) (Ici 0) := by
  refine continuousOn_finsetSum _ fun j _ => ?_
  refine continuousOn_const.div (by fun_prop) fun Λ hΛ => ?_
  have : 0 ≤ Λ := hΛ
  nlinarith [hR j]

-- The endemic force of infection through `h`.
theorem endemicForce_eq_sSup (q R : ι → ℝ) :
    endemicForce q R = sSup {Λ ∈ Icc (0 : ℝ) 1 | 1 ≤ ratioSum q R Λ} := rfl

-- The endemic force of infection for `R_net > 1`: the unique `Λ` in `(0, 1)` with
-- `∑_j w_j R_j / (1 + R_j Λ) = 1`.
theorem endemicForce_spec [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    (h1 : 1 < netReproductionNumber q R) :
    0 < endemicForce q R ∧ endemicForce q R < 1 ∧ ratioSum q R (endemicForce q R) = 1 := by
  have hc : ContinuousOn (ratioSum q R) (Icc 0 1) :=
    (continuousOn_ratioSum hR).mono Icc_subset_Ici_self
  obtain ⟨Λ₀, hΛ₀, hΛ₀1⟩ := intermediate_value_Icc' zero_le_one hc
    ⟨(ratioSum_one_lt hq hR).le, by rw [ratioSum_zero]; exact h1.le⟩
  have hanti := ratioSum_strictAntiOn hq hR
  have hset : {Λ ∈ Icc (0 : ℝ) 1 | 1 ≤ ratioSum q R Λ} = Icc 0 Λ₀ := by
    ext Λ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h0, -⟩, h⟩
      refine ⟨h0, ?_⟩
      by_contra! hlt
      have := hanti (mem_Ici.2 hΛ₀.1) (mem_Ici.2 h0) hlt
      linarith
    · rintro ⟨h0, hle⟩
      refine ⟨⟨h0, hle.trans hΛ₀.2⟩, ?_⟩
      rw [← hΛ₀1]
      exact hanti.antitoneOn (mem_Ici.2 h0) (mem_Ici.2 hΛ₀.1) hle
  have hΛ₀0 : Λ₀ ≠ 0 := by
    rintro rfl
    rw [ratioSum_zero] at hΛ₀1
    linarith
  have hΛ₀1' : Λ₀ ≠ 1 := by
    rintro rfl
    linarith [ratioSum_one_lt hq hR (R := R)]
  have hE : endemicForce q R = Λ₀ := by
    rw [endemicForce_eq_sSup, hset, csSup_Icc hΛ₀.1]
  rw [hE]
  exact ⟨lt_of_le_of_ne hΛ₀.1 (Ne.symm hΛ₀0), lt_of_le_of_ne hΛ₀.2 hΛ₀1', hΛ₀1⟩

-- Below the threshold the endemic force of infection is `0`.
theorem endemicForce_eq_zero [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    (h1 : netReproductionNumber q R ≤ 1) : endemicForce q R = 0 := by
  have hsub : {Λ ∈ Icc (0 : ℝ) 1 | 1 ≤ ratioSum q R Λ} ⊆ {0} := by
    rintro Λ ⟨⟨h0, -⟩, h⟩
    by_contra hne
    have hpos : 0 < Λ := lt_of_le_of_ne h0 (Ne.symm hne)
    have := ratioSum_strictAntiOn hq hR (mem_Ici.2 le_rfl) (mem_Ici.2 h0) hpos
    rw [ratioSum_zero] at this
    linarith
  rw [endemicForce_eq_sSup]
  rcases Set.eq_empty_or_nonempty {Λ ∈ Icc (0 : ℝ) 1 | 1 ≤ ratioSum q R Λ} with he | hne
  · rw [he, Real.sSup_empty]
  · rw [(Set.Nonempty.subset_singleton_iff hne).1 hsub, csSup_singleton]

-- The endemic force of infection is nonnegative.
theorem endemicForce_nonneg [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) :
    0 ≤ endemicForce q R := by
  rcases le_or_gt (netReproductionNumber q R) 1 with h | h
  · rw [endemicForce_eq_zero hq hR h]
  · exact (endemicForce_spec hq hR h).1.le

-- The endemic force of infection is positive exactly above the threshold.
theorem endemicForce_pos_iff [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) :
    0 < endemicForce q R ↔ 1 < netReproductionNumber q R := by
  refine ⟨fun h => ?_, fun h => (endemicForce_spec hq hR h).1⟩
  by_contra! hle
  rw [endemicForce_eq_zero hq hR hle] at h
  exact lt_irrefl _ h

-- A positive `Λ` with `∑_j w_j R_j / (1 + R_j Λ) = 1` is the endemic force of infection.
theorem eq_endemicForce [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) {Λ : ℝ}
    (hΛ : 0 < Λ) (h : ratioSum q R Λ = 1) : Λ = endemicForce q R := by
  have hanti := ratioSum_strictAntiOn hq hR
  have h1 : 1 < netReproductionNumber q R := by
    rw [← ratioSum_zero, ← h]
    exact hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hΛ.le) hΛ
  obtain ⟨hE0, -, hE⟩ := endemicForce_spec hq hR h1
  exact hanti.injOn (mem_Ici.2 hΛ.le) (mem_Ici.2 hE0.le) (h.trans hE.symm)

-- The endemic prevalences are nonnegative.
theorem endemicPrevalence_nonneg [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) (i : ι) :
    0 ≤ endemicPrevalence q R i := by
  have := endemicForce_nonneg hq hR
  have := hR i
  unfold endemicPrevalence
  positivity

-- The endemic prevalences are below `1`.
theorem endemicPrevalence_lt_one [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) (i : ι) :
    endemicPrevalence q R i < 1 := by
  have := endemicForce_nonneg hq hR
  have := hR i
  unfold endemicPrevalence
  rw [div_lt_one (by positivity)]
  linarith

-- Above the threshold the endemic prevalences are positive.
theorem endemicPrevalence_pos [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    (h1 : 1 < netReproductionNumber q R) (i : ι) : 0 < endemicPrevalence q R i := by
  have := (endemicForce_spec hq hR h1).1
  have := hR i
  unfold endemicPrevalence
  positivity

-- Below the threshold the endemic prevalences vanish.
theorem endemicPrevalence_eq_zero [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    (h1 : netReproductionNumber q R ≤ 1) : endemicPrevalence q R = 0 := by
  funext i
  simp [endemicPrevalence, endemicForce_eq_zero hq hR h1]

-- The endemic prevalences reproduce the endemic force of infection.
theorem forceOfInfection_endemicPrevalence [Nonempty ι] (hq : ∀ i, 0 < q i)
    (hR : ∀ i, 0 < R i) : forceOfInfection q R (endemicPrevalence q R) = endemicForce q R := by
  rcases le_or_gt (netReproductionNumber q R) 1 with h | h
  · simp [endemicPrevalence_eq_zero hq hR h, forceOfInfection, endemicForce_eq_zero hq hR h]
  · obtain ⟨-, -, hE⟩ := endemicForce_spec hq hR h
    calc forceOfInfection q R (endemicPrevalence q R)
        = endemicForce q R * ratioSum q R (endemicForce q R) := by
          simp only [forceOfInfection, endemicPrevalence, ratioSum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = endemicForce q R := by rw [hE, mul_one]

-- The equilibrium relation `R_i Λ* (1 - I*_i) = I*_i`.
theorem equilibrium_relation [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    (i : ι) : R i * endemicForce q R * (1 - endemicPrevalence q R i) = endemicPrevalence q R i := by
  have := endemicForce_nonneg hq hR
  have hd : 0 < 1 + R i * endemicForce q R := by nlinarith [hR i]
  unfold endemicPrevalence
  field_simp
  ring

-- The endemic prevalences are an equilibrium of the dynamics.
theorem field_endemicPrevalence [Nonempty ι] (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) (γ : ℝ) :
    field γ q R (endemicPrevalence q R) = 0 := by
  funext i
  simp only [field, forceOfInfection_endemicPrevalence hq hR, equilibrium_relation hq hR i,
    sub_self, mul_zero, Pi.zero_apply]

/-- **Equilibria under proportionate mixing.** For a positive recovery rate, positive population
fractions and positive reproduction numbers, every equilibrium of the SIS dynamics under
proportionate mixing in `[0, 1]^ι` is the disease-free state `0` or the endemic prevalences
`I*_i = R_i Λ / (1 + R_i Λ)`; these are positive exactly when the net reproduction number exceeds
`1`, and `0` otherwise.

Source: D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social
dilemmas of sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022),
e1010670, after Eq. (10), for two groups: "there exists a unique endemic equilibrium". -/
theorem eq_endemicPrevalence_of_field_eq_zero [Nonempty ι] (hq : ∀ i, 0 < q i)
    (hR : ∀ i, 0 < R i) {γ : ℝ} (hγ : 0 < γ) {I : ι → ℝ} (hI : ∀ i, I i ∈ Set.Icc (0 : ℝ) 1)
    (h : field γ q R I = 0) : I = 0 ∨ I = endemicPrevalence q R := by
  set Λ := forceOfInfection q R I with hΛdef
  have hΛ0 : 0 ≤ Λ := forceOfInfection_nonneg hq hR fun j => (hI j).1
  have hrel : ∀ i, I i = R i * Λ / (1 + R i * Λ) := by
    intro i
    have hi := congrFun h i
    simp only [field, Pi.zero_apply, mul_eq_zero, hγ.ne', false_or] at hi
    have hd : 0 < 1 + R i * Λ := by nlinarith [hR i]
    rw [eq_div_iff hd.ne']
    linarith
  rcases eq_or_lt_of_le hΛ0 with h0 | hpos
  · left
    funext i
    rw [hrel i, ← h0]
    simp
  · right
    have hratio : ratioSum q R Λ = 1 := by
      have hΛeq : Λ = Λ * ratioSum q R Λ := by
        conv_lhs => rw [hΛdef, forceOfInfection]
        simp only [ratioSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hrel j]
        ring
      field_simp at hΛeq
      nlinarith
    have hE : Λ = endemicForce q R := eq_endemicForce hq hR hpos hratio
    funext i
    rw [hrel i, endemicPrevalence, ← hE]


/-! ### Relabeling, a lower bound and continuity of the endemic force of infection -/

-- Relabeling the groups does not change the endemic force of infection.
theorem endemicForce_comp_equiv (e : ι ≃ ι) (q R : ι → ℝ) :
    endemicForce (q ∘ e) (R ∘ e) = endemicForce q R := by
  have hw : ∀ j, contactWeight (q ∘ e) (R ∘ e) j = contactWeight q R (e j) := fun j => by
    simp only [contactWeight, Function.comp_apply]
    congr 1
    exact Equiv.sum_comp e (fun k => q k * R k)
  have hsum : ∀ Λ : ℝ, ∑ j, contactWeight (q ∘ e) (R ∘ e) j * (R ∘ e) j / (1 + (R ∘ e) j * Λ) =
      ∑ j, contactWeight q R j * R j / (1 + R j * Λ) := fun Λ => by
    simp only [hw, Function.comp_apply]
    exact Equiv.sum_comp e (fun j => contactWeight q R j * R j / (1 + R j * Λ))
  unfold endemicForce
  simp only [hsum]

-- Relabeling the groups relabels the endemic prevalences.
theorem endemicPrevalence_comp_equiv (e : ι ≃ ι) (q R : ι → ℝ) (i : ι) :
    endemicPrevalence (q ∘ e) (R ∘ e) i = endemicPrevalence q R (e i) := by
  simp only [endemicPrevalence, endemicForce_comp_equiv, Function.comp_apply]

-- The endemic force of infection lies in `[0, 1]`.
theorem endemicForce_mem_Icc (q R : ι → ℝ) : endemicForce q R ∈ Set.Icc (0 : ℝ) 1 := by
  unfold endemicForce
  exact ⟨Real.sSup_nonneg fun x hx => hx.1.1, Real.sSup_le (fun x hx => hx.1.2) zero_le_one⟩

-- The fixed-point identity `Λ* (∑_j w_j R_j / (1 + R_j Λ*) - 1) = 0`.
theorem endemicForce_mul_ratioSum [Nonempty ι] {q R : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hR : ∀ i, 0 < R i) : endemicForce q R * (ratioSum q R (endemicForce q R) - 1) = 0 := by
  rcases le_or_gt (netReproductionNumber q R) 1 with h | h
  · rw [endemicForce_eq_zero hq hR h, zero_mul]
  · rw [(endemicForce_spec hq hR h).2.2, sub_self, mul_zero]

-- A lower bound `(R_net - 1) / R_max` on the endemic force of infection.
theorem le_endemicForce [Nonempty ι] {q R : ι → ℝ} (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    {Rmax : ℝ} (hRmax : ∀ i, R i ≤ Rmax) (h1 : 1 < netReproductionNumber q R) :
    (netReproductionNumber q R - 1) / Rmax ≤ endemicForce q R := by
  obtain ⟨hpos, -, hE⟩ := endemicForce_spec hq hR h1
  set Λ := endemicForce q R
  have hRmax0 : 0 < Rmax := (hR (Classical.arbitrary ι)).trans_le (hRmax _)
  have hd : 0 < 1 + Rmax * Λ := by positivity
  have hle : netReproductionNumber q R / (1 + Rmax * Λ) ≤ ratioSum q R Λ := by
    rw [← sum_contactWeight_mul, Finset.sum_div]
    refine Finset.sum_le_sum fun j _ => ?_
    have hw := mul_pos (contactWeight_pos hq hR j) (hR j)
    refine div_le_div_of_nonneg_left hw.le (by nlinarith [hR j]) ?_
    nlinarith [hRmax j]
  rw [hE, div_le_one hd] at hle
  rw [div_le_iff₀ hRmax0]
  linarith

private theorem continuousAt_sum' {α : Type*} [TopologicalSpace α] {F : ι → α → ℝ} {x : α}
    (h : ∀ j, ContinuousAt (F j) x) : ContinuousAt (fun p => ∑ j, F j p) x :=
  tendsto_finsetSum _ fun j _ => h j

private theorem continuousAt_ratioSum [Nonempty ι] {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 < q₀ i) {L : ℝ} (hL : 0 ≤ L) :
    ContinuousAt (fun p : (ι → ℝ) × ℝ => ratioSum p.1 R p.2) (q₀, L) := by
  have hS : (∑ k, q₀ k * R k) ≠ 0 := (sum_pos' hq₀ hR).ne'
  unfold ratioSum contactWeight
  refine continuousAt_sum' (fun j => ?_)
  refine ContinuousAt.div ?_ ?_ ?_
  · refine ContinuousAt.mul (ContinuousAt.div ?_ ?_ hS) continuousAt_const
    · exact ((continuous_apply j).comp continuous_fst).continuousAt.mul continuousAt_const
    · exact continuousAt_sum' fun k =>
        ((continuous_apply k).comp continuous_fst).continuousAt.mul continuousAt_const
  · exact continuousAt_const.add (continuousAt_const.mul continuous_snd.continuousAt)
  · have := hR j
    simp only
    nlinarith

private theorem continuousAt_netReproductionNumber [Nonempty ι] {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 < q₀ i) :
    ContinuousAt (fun q => netReproductionNumber q R) q₀ := by
  unfold netReproductionNumber
  refine ContinuousAt.div ?_ ?_ (sum_pos' hq₀ hR).ne'
  · exact continuousAt_sum' fun k => (continuous_apply k).continuousAt.mul continuousAt_const
  · exact continuousAt_sum' fun k => (continuous_apply k).continuousAt.mul continuousAt_const

/-- **Continuity of the endemic force of infection.** For positive reproduction numbers, the
endemic force of infection depends continuously on the population fractions of the groups, on
the set where they are all positive, across the threshold `R_net = 1` too.

Source: derived here, for the endemic equilibria of D. B. Cooney, D. H. Morris, S. A. Levin,
D. I. Rubenstein and P. Romanczuk, "Social dilemmas of sociality due to beneficial and costly
contagion", PLoS Comput. Biol. 18(11) (2022), e1010670, whose replicator analysis uses them as
functions of the mutant frequency. -/
theorem continuousOn_endemicForce [Nonempty ι] {R : ι → ℝ} (hR : ∀ i, 0 < R i) :
    ContinuousOn (fun q => endemicForce q R) {q | ∀ i, 0 < q i} := by
  intro q₀ hq₀
  have hopen : IsOpen {q : ι → ℝ | ∀ i, 0 < q i} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  refine ContinuousAt.continuousWithinAt ?_
  have hpos : ∀ᶠ q in 𝓝 q₀, ∀ i, 0 < q i := hopen.mem_nhds hq₀
  obtain ⟨Rmax, hRmax⟩ : ∃ Rmax, ∀ i, R i ≤ Rmax :=
    ⟨Finset.univ.sup' Finset.univ_nonempty R, fun i => Finset.le_sup' R (Finset.mem_univ i)⟩
  have hRmax0 : 0 < Rmax := (hR (Classical.arbitrary ι)).trans_le (hRmax _)
  refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun q => endemicForce_mem_Icc q R) fun L hL hclus => ?_
  -- cluster points solve the fixed-point identity
  have hfix : L * (ratioSum q₀ R L - 1) = 0 := by
    by_contra hne
    have hc : ContinuousAt (fun p : (ι → ℝ) × ℝ => p.2 * (ratioSum p.1 R p.2 - 1)) (q₀, L) :=
      continuous_snd.continuousAt.mul ((continuousAt_ratioSum hR hq₀ hL.1).sub continuousAt_const)
    have hev := hc.eventually_ne hne
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
    obtain ⟨q, hqV, hqU, hqpos⟩ :=
      ((mapClusterPt_iff_frequently.1 hclus V hV).and_eventually (Filter.inter_mem hU hpos)).exists
    exact hUV (Set.mk_mem_prod hqU hqV) (endemicForce_mul_ratioSum hqpos hR)
  change L = endemicForce q₀ R
  rcases le_or_gt (netReproductionNumber q₀ R) 1 with h1 | h1
  · rw [endemicForce_eq_zero hq₀ hR h1]
    by_contra hL0
    have hLpos : 0 < L := lt_of_le_of_ne hL.1 (Ne.symm hL0)
    have := ratioSum_strictAntiOn hq₀ hR (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hL.1) hLpos
    rw [ratioSum_zero] at this
    have : L * (ratioSum q₀ R L - 1) < 0 := mul_neg_of_pos_of_neg hLpos (by linarith)
    linarith
  · -- cluster points stay above `(R_net - 1) / R_max`
    have hlow : (netReproductionNumber q₀ R - 1) / Rmax ≤ L := by
      by_contra! hlt
      have h1c : ContinuousAt ((fun q => netReproductionNumber q R) ∘ Prod.fst) (q₀, L) :=
        ContinuousAt.comp (x := (q₀, L)) (continuousAt_netReproductionNumber hR hq₀)
          continuous_fst.continuousAt
      have hc : ContinuousAt
          (fun p : (ι → ℝ) × ℝ => (netReproductionNumber p.1 R - 1) / Rmax - p.2) (q₀, L) :=
        ((h1c.sub continuousAt_const).div_const Rmax).sub continuous_snd.continuousAt
      have hev := hc.eventually (lt_mem_nhds (sub_pos.2 hlt))
      obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
      have hnet : ∀ᶠ q in 𝓝 q₀, 1 < netReproductionNumber q R :=
        (continuousAt_netReproductionNumber hR hq₀).eventually (lt_mem_nhds h1)
      obtain ⟨q, hqV, hqU, hqpos, hqnet⟩ :=
        ((mapClusterPt_iff_frequently.1 hclus V hV).and_eventually
          (Filter.inter_mem hU (hpos.and hnet))).exists
      have h1' := hUV (Set.mk_mem_prod hqU hqV)
      have h2 := le_endemicForce hqpos hR hRmax hqnet
      simp only [Set.mem_ofPred_eq] at h1'
      linarith
    have hLpos : 0 < L := lt_of_lt_of_le (div_pos (by linarith) hRmax0) hlow
    have hratio : ratioSum q₀ R L = 1 := by
      rcases mul_eq_zero.1 hfix with h | h
      · linarith
      · linarith
    exact eq_endemicForce hq₀ hR hLpos hratio

end Equilibrium

/-! ### Solutions -/

section Solutions

variable {γ : ℝ} {q R : ι → ℝ} {I : ℝ → ι → ℝ}

-- The rank-one contact matrix `γ R_i w_j`.
noncomputable def contactMatrix (γ : ℝ) (q R : ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => γ * R i * contactWeight q R j

-- The field is the network Levins field of the rank-one contact matrix.
theorem field_eq_levinsField (γ : ℝ) (q R : ι → ℝ) :
    field γ q R = LevinsNetwork.field (contactMatrix γ q R) (fun _ => γ) := by
  funext J i
  have h : ∀ j, γ * R i * contactWeight q R j * J j = γ * R i * (contactWeight q R j * J j) :=
    fun j => by ring
  simp only [field, LevinsNetwork.field, contactMatrix, forceOfInfection, Matrix.mulVec,
    dotProduct, h, ← Finset.mul_sum]
  ring

-- A solution is a solution of the network Levins model.
theorem IsSolution.toLevins (hI : IsSolution γ q R I) :
    LevinsNetwork.IsSolution (contactMatrix γ q R) (fun _ => γ) I :=
  ⟨fun t ht => by rw [← field_eq_levinsField]; exact hI t ht⟩

-- Solutions starting in `[0, 1]^ι` stay there.
theorem IsSolution.mem_Icc [Nonempty ι] (hI : IsSolution γ q R I) (hγ : 0 ≤ γ)
    (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i) (h0 : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) (i : ι) : I t i ∈ Set.Icc (0 : ℝ) 1 :=
  hI.toLevins.mem_Icc (fun i j => mul_nonneg (mul_nonneg hγ (hR i).le)
    (contactWeight_pos hq hR j).le) (fun _ => hγ) h0 ht i

-- The derivative of one group's prevalence.
theorem IsSolution.hasDerivAt_apply (hI : IsSolution γ q R I) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    HasDerivAt (fun s => I s i) (field γ q R (I t) i) t :=
  hasDerivAt_pi.1 (hI t ht) i

-- The derivative of the force of infection along a solution.
theorem IsSolution.hasDerivAt_force (hI : IsSolution γ q R I) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s => forceOfInfection q R (I s))
      (∑ j, contactWeight q R j * field γ q R (I t) j) t :=
  HasDerivAt.fun_sum fun j _ => (hI.hasDerivAt_apply ht j).const_mul (contactWeight q R j)

end Solutions

/-! ### Monotonicity from a derivative sign -/

-- A function with nonpositive derivative at every `t ≥ a` is antitone on `[a, ∞)`.
private theorem antitoneOn_Ici_of_hasDerivAt {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t, a ≤ t → HasDerivAt g (g' t) t) (hg' : ∀ t, a ≤ t → g' t ≤ 0) :
    AntitoneOn g (Ici a) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g') (convex_Ici a)
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (hg t (le_of_lt ht)).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact hg' t (le_of_lt ht)

-- A function with nonnegative derivative at every `t ≥ a` is monotone on `[a, ∞)`.
private theorem monotoneOn_Ici_of_hasDerivAt {g g' : ℝ → ℝ} {a : ℝ}
    (hg : ∀ t, a ≤ t → HasDerivAt g (g' t) t) (hg' : ∀ t, a ≤ t → 0 ≤ g' t) :
    MonotoneOn g (Ici a) := by
  have h := antitoneOn_Ici_of_hasDerivAt (g := fun t => -g t) (g' := fun t => -g' t)
    (fun t ht => (hg t ht).neg) (fun t ht => by linarith [hg' t ht])
  intro x hx y hy hxy
  have := h hx hy hxy
  simp only at this
  linarith

/-! ### Die-out below the threshold -/

section DieOut

variable [Nonempty ι] {γ : ℝ} {q R : ι → ℝ} {I : ℝ → ι → ℝ}

/-- **Die-out under proportionate mixing.** If the net reproduction number `R_net` is below `1`,
every solution starting in `[0, 1]^ι` decays exponentially: for every group `i` and `t ≥ 0`,
`0 ≤ I_i(t) ≤ (I_i(0) + R_i Λ(0) / R_net) e^{-γ (1 - R_net) t}`, where `Λ(0) = ∑_j w_j I_j(0)`.

Source: D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social
dilemmas of sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022),
e1010670, after Eq. (10), which cites H. W. Hethcote and J. A. Yorke for the global stability of
the disease-free state of two groups. -/
theorem exp_bound_of_netReproductionNumber_lt_one (hγ : 0 < γ) (hq : ∀ i, 0 < q i)
    (hR : ∀ i, 0 < R i) (h1 : netReproductionNumber q R < 1) (hI : IsSolution γ q R I)
    (h0 : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    0 ≤ I t i ∧ I t i ≤ (I 0 i + R i * forceOfInfection q R (I 0) / netReproductionNumber q R) *
      exp (-(γ * (1 - netReproductionNumber q R)) * t) := by
  set Rn := netReproductionNumber q R with hRn
  have hRn0 : 0 < Rn := netReproductionNumber_pos hq hR
  set κ := γ * (1 - Rn) with hκ
  have hκ0 : 0 < κ := mul_pos hγ (by linarith)
  have hbox := fun s (hs : 0 ≤ s) j => hI.mem_Icc hγ.le hq hR h0 hs j
  set Λ : ℝ → ℝ := fun s => forceOfInfection q R (I s) with hΛ
  have hΛ0 : ∀ s, 0 ≤ s → 0 ≤ Λ s := fun s hs =>
    forceOfInfection_nonneg hq hR fun j => (hbox s hs j).1
  -- `Λ' ≤ -κ Λ`
  have hΛ' : ∀ s, 0 ≤ s → ∑ j, contactWeight q R j * field γ q R (I s) j ≤ -κ * Λ s := by
    intro s hs
    have hterm : ∀ j, contactWeight q R j * field γ q R (I s) j ≤
        γ * (contactWeight q R j * R j * Λ s - contactWeight q R j * I s j) := by
      intro j
      have hw := (contactWeight_pos hq hR j).le
      have hb := hbox s hs j
      have : R j * Λ s * (1 - I s j) ≤ R j * Λ s := by
        have := mul_nonneg (hR j).le (hΛ0 s hs)
        nlinarith [hb.1]
      simp only [field]
      have := mul_le_mul_of_nonneg_left this hw
      nlinarith [hγ]
    calc ∑ j, contactWeight q R j * field γ q R (I s) j
        ≤ ∑ j, γ * (contactWeight q R j * R j * Λ s - contactWeight q R j * I s j) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = γ * (Rn * Λ s - Λ s) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_contactWeight_mul]
          rfl
      _ = -κ * Λ s := by rw [hκ]; ring
  -- `Λ(s) ≤ Λ(0) e^{-κ s}`
  have hΛexp : ∀ s, 0 ≤ s → Λ s ≤ Λ 0 * exp (-κ * s) := by
    have hanti := antitoneOn_Ici_of_hasDerivAt (a := 0) (g := fun s => exp (κ * s) * Λ s)
      (g' := fun s => exp (κ * s) * κ * Λ s +
        exp (κ * s) * ∑ j, contactWeight q R j * field γ q R (I s) j)
      (fun s hs => by
        have h1 := ((hasDerivAt_id s).const_mul κ).exp
        simp only [mul_one] at h1
        exact h1.mul (hI.hasDerivAt_force hs))
      (fun s hs => by
        have := hΛ' s hs
        have he := exp_pos (κ * s)
        nlinarith)
    intro s hs
    have := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simp only [mul_zero, exp_zero, one_mul] at this
    rw [show -κ * s = -(κ * s) by ring, exp_neg]
    rw [← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
    exact this
  -- each group
  refine ⟨(hbox t ht i).1, ?_⟩
  have hγκ : γ - κ = γ * Rn := by rw [hκ]; ring
  set c := γ * R i * Λ 0 / (γ - κ) with hc
  have hanti := antitoneOn_Ici_of_hasDerivAt (a := 0)
    (g := fun s => exp (γ * s) * I s i - c * exp ((γ - κ) * s))
    (g' := fun s => (exp (γ * s) * γ * I s i + exp (γ * s) * field γ q R (I s) i) -
      c * (exp ((γ - κ) * s) * (γ - κ)))
    (fun s hs => by
      have h1 := ((hasDerivAt_id s).const_mul γ).exp
      have h2 := ((hasDerivAt_id s).const_mul (γ - κ)).exp
      simp only [mul_one] at h1 h2
      exact (h1.mul (hI.hasDerivAt_apply hs i)).sub (h2.const_mul c))
    (fun s hs => by
      have hb := hbox s hs i
      have hΛs := hΛexp s hs
      have hfi : field γ q R (I s) i ≤ γ * R i * Λ s - γ * I s i := by
        have hΛd : forceOfInfection q R (I s) = Λ s := rfl
        simp only [field, hΛd]
        have := mul_nonneg (mul_nonneg hγ.le (mul_nonneg (hR i).le (hΛ0 s hs))) hb.1
        nlinarith
      have he := exp_pos (γ * s)
      have hcκ : c * (exp ((γ - κ) * s) * (γ - κ)) = γ * R i * Λ 0 * exp ((γ - κ) * s) := by
        rw [hc]; field_simp [show γ - κ ≠ 0 by rw [hγκ]; positivity]
      have hsplit : exp ((γ - κ) * s) = exp (γ * s) * exp (-κ * s) := by
        rw [← exp_add]; ring_nf
      rw [hcκ, hsplit]
      have : exp (γ * s) * field γ q R (I s) i ≤
          exp (γ * s) * (γ * R i * (Λ 0 * exp (-κ * s)) - γ * I s i) := by
        refine mul_le_mul_of_nonneg_left (hfi.trans ?_) he.le
        have := mul_le_mul_of_nonneg_left hΛs (mul_nonneg hγ.le (hR i).le)
        linarith
      nlinarith)
  have hle := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  simp only [mul_zero, exp_zero, one_mul, mul_one] at hle
  -- `e^{γ t} I_i(t) ≤ I_i(0) + c e^{(γ - κ) t}`
  have hc0 : 0 ≤ c := by
    rw [hc, hγκ]
    exact div_nonneg (mul_nonneg (mul_nonneg hγ.le (hR i).le) (hΛ0 0 le_rfl))
      (mul_pos hγ hRn0).le
  have key : exp (γ * t) * I t i ≤ I 0 i + c * exp ((γ - κ) * t) := by linarith
  have hexp1 : exp (-(γ * t)) ≤ exp (-κ * t) := by
    apply exp_le_exp.2
    have : κ ≤ γ := by rw [hκ]; nlinarith [hRn0]
    nlinarith
  have hcval : c = R i * Λ 0 / Rn := by
    rw [hc, hγκ]; field_simp
  calc I t i = exp (-(γ * t)) * (exp (γ * t) * I t i) := by
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    _ ≤ exp (-(γ * t)) * (I 0 i + c * exp ((γ - κ) * t)) :=
        mul_le_mul_of_nonneg_left key (exp_pos _).le
    _ = exp (-(γ * t)) * I 0 i + c * exp (-κ * t) := by
        rw [mul_add, mul_left_comm, ← exp_add]; ring_nf
    _ ≤ exp (-κ * t) * I 0 i + c * exp (-κ * t) := by
        gcongr
        exact (hbox 0 le_rfl i).1
    _ = (I 0 i + R i * forceOfInfection q R (I 0) / Rn) * exp (-κ * t) := by
        rw [hcval]; ring
    _ = _ := by rw [show -κ * t = -(γ * (1 - Rn)) * t by rw [hκ]]

end DieOut

/-! ### Convergence to the endemic equilibrium above the threshold -/

section Endemic

variable [Nonempty ι]

-- The right Dini derivative of a finite maximum is at most the largest derivative of the
-- functions attaining it.
private theorem eventually_slope_sup'_lt {g : ι → ℝ → ℝ} {d : ι → ℝ} {x r : ℝ}
    (hg : ∀ i, HasDerivAt (g i) (d i) x)
    (hr : ∀ i, g i x = Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) → d i < r) :
    ∀ᶠ z in 𝓝[>] x,
      slope (fun s => Finset.univ.sup' Finset.univ_nonempty (fun j => g j s)) x z < r := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) with hM
  have key : ∀ i, ∀ᶠ z in 𝓝[>] x, g i z < M + r * (z - x) := by
    intro i
    by_cases hi : g i x = M
    · have hs : Tendsto (slope (g i) x) (𝓝[>] x) (𝓝 (d i)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hg i)).mono_left
          (nhdsWithin_mono _ fun z hz => ne_of_gt (mem_Ioi.1 hz))
      filter_upwards [hs.eventually (gt_mem_nhds (hr i hi)), self_mem_nhdsWithin]
        with z hz (hzx : x < z)
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx)] at hz
      linarith
    · have hlt : g i x < M :=
        lt_of_le_of_ne (Finset.le_sup' (fun j => g j x) (Finset.mem_univ i)) hi
      have hc : Tendsto (fun z => M + r * (z - x) - g i z) (𝓝[>] x) (𝓝 (M - g i x)) := by
        have h1 : Tendsto (fun z => M + r * (z - x)) (𝓝[>] x) (𝓝 M) := by
          have : Tendsto (fun z => M + r * (z - x)) (𝓝 x) (𝓝 (M + r * (x - x))) :=
            (continuous_const.add
              (continuous_const.mul (continuous_id.sub continuous_const))).tendsto x
          rw [sub_self, mul_zero, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact h1.sub ((hg i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.2 hlt))] with z hz
      linarith
  filter_upwards [eventually_all.2 key, self_mem_nhdsWithin] with z hz (hzx : x < z)
  rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx)]
  have : Finset.univ.sup' Finset.univ_nonempty (fun j => g j z) < M + r * (z - x) :=
    (Finset.sup'_lt_iff _).2 fun j _ => hz j
  linarith

-- A barrier for a finite maximum: if at every index attaining the maximum, between `L + ε` and
-- `L + ε + C`, the derivative is at most `-κ (g_i - L)`, the maximum stays below
-- `L + ε + C e^{-κ (x - a)}`.
private theorem sup'_le_barrier {g g' : ι → ℝ → ℝ} {a L κ ε C : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hC : 0 ≤ C) (hg : ∀ i x, a ≤ x → HasDerivAt (g i) (g' i x) x)
    (h0 : Finset.univ.sup' Finset.univ_nonempty (fun j => g j a) ≤ L + ε + C)
    (hd : ∀ x, a ≤ x → ∀ i, g i x = Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) →
      L + ε ≤ g i x → g i x ≤ L + ε + C → g' i x ≤ -κ * (g i x - L)) {x : ℝ} (hx : a ≤ x) :
    Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) ≤ L + ε + C * exp (-κ * (x - a)) := by
  set M : ℝ → ℝ := fun s => Finset.univ.sup' Finset.univ_nonempty (fun j => g j s) with hMdef
  set B : ℝ → ℝ := fun s => L + ε + C * exp (-κ * (s - a)) with hBdef
  set B' : ℝ → ℝ := fun s => C * (exp (-κ * (s - a)) * (-κ)) with hB'def
  set act : ℝ → Finset ι := fun s => Finset.univ.filter (fun i => g i s = M s) with hact
  have hactne : ∀ s, (act s).Nonempty := fun s => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => g j s)
    exact ⟨i, by simp [act, M, hi]⟩
  set F' : ℝ → ℝ := fun s => (act s).sup' (hactne s) (fun i => g' i s) with hF'
  have hBd : ∀ s, HasDerivAt B (B' s) s := fun s => by
    have h1 := (((hasDerivAt_id s).sub_const a).const_mul (-κ)).exp
    simp only [mul_one] at h1
    exact (h1.const_mul C).const_add (L + ε)
  have hcomp := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := M) (f' := F')
    (a := a) (b := x) ?_ ?_ (B := B) (B' := B') ?_ ?_ ?_ ?_ (right_mem_Icc.2 hx)
  · exact hcomp
  · exact ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ s hs =>
      (hg i s hs.1).continuousAt.continuousWithinAt
  · intro s hs r hr
    refine (eventually_slope_sup'_lt (fun i => hg i s hs.1) fun i hi => ?_).frequently
    have hmem : i ∈ act s := by simp [act, M, hi]
    exact lt_of_le_of_lt (Finset.le_sup' (fun i => g' i s) hmem) hr
  · simp only [B, sub_self, mul_zero, exp_zero, mul_one]
    exact h0
  · exact fun s _ => (hBd s).continuousAt.continuousWithinAt
  · exact fun s _ => (hBd s).hasDerivWithinAt
  · intro s hs hMB
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hiM : g i s = M s := (Finset.mem_filter.1 hi).2
    have hexp : exp (-κ * (s - a)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hs.1])
    have hexp0 := exp_pos (-κ * (s - a))
    have h1 : L + ε ≤ g i s := by
      rw [hiM, hMB]; simp only [B]; nlinarith
    have h2 : g i s ≤ L + ε + C := by
      rw [hiM, hMB]; simp only [B]; nlinarith
    have hgi := hd s hs.1 i hiM h1 h2
    have hval : B' s = -κ * (g i s - L - ε) := by
      rw [hiM, hMB]; simp only [B, B']; ring
    rw [hval]
    nlinarith

variable {γ : ℝ} {q R : ι → ℝ} {I : ℝ → ι → ℝ}

-- Every group is infected at every positive time, once some group is.
private theorem pos_of_ne_zero (hγ : 0 < γ) (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    (hI : IsSolution γ q R I) (h0 : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) (hne : I 0 ≠ 0) {t : ℝ}
    (ht : 0 < t) (i : ι) : 0 < I t i := by
  have hbox := fun s (hs : 0 ≤ s) j => hI.mem_Icc hγ.le hq hR h0 hs j
  set Λ : ℝ → ℝ := fun s => forceOfInfection q R (I s) with hΛ
  -- `Λ(0) > 0`
  have hΛ00 : 0 < Λ 0 := by
    obtain ⟨k, hk⟩ : ∃ k, I 0 k ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hkpos : 0 < I 0 k := lt_of_le_of_ne (h0 k).1 (Ne.symm hk)
    calc 0 < contactWeight q R k * I 0 k := mul_pos (contactWeight_pos hq hR k) hkpos
      _ ≤ Λ 0 := Finset.single_le_sum (f := fun j => contactWeight q R j * I 0 j)
          (fun j _ => mul_nonneg (contactWeight_pos hq hR j).le (h0 j).1) (Finset.mem_univ k)
  -- `e^{γ s} Λ(s)` is nondecreasing, so `Λ(s) > 0`
  have hΛpos : ∀ s, 0 ≤ s → 0 < Λ s := by
    have hmono := monotoneOn_Ici_of_hasDerivAt (a := 0) (g := fun s => exp (γ * s) * Λ s)
      (g' := fun s => exp (γ * s) * γ * Λ s +
        exp (γ * s) * ∑ j, contactWeight q R j * field γ q R (I s) j)
      (fun s hs => by
        have h1 := ((hasDerivAt_id s).const_mul γ).exp
        simp only [mul_one] at h1
        exact h1.mul (hI.hasDerivAt_force hs))
      (fun s hs => by
        have hsum : -(γ * Λ s) ≤ ∑ j, contactWeight q R j * field γ q R (I s) j := by
          have hterm : ∀ j, -(γ * (contactWeight q R j * I s j)) ≤
              contactWeight q R j * field γ q R (I s) j := by
            intro j
            have hw := (contactWeight_pos hq hR j).le
            have hb := hbox s hs j
            have hΛs : 0 ≤ Λ s := forceOfInfection_nonneg hq hR fun j => (hbox s hs j).1
            have : 0 ≤ R j * Λ s * (1 - I s j) :=
              mul_nonneg (mul_nonneg (hR j).le hΛs) (by linarith [hb.2])
            simp only [field]
            have := mul_nonneg hw this
            nlinarith
          calc -(γ * Λ s) = ∑ j, -(γ * (contactWeight q R j * I s j)) := by
                simp only [Λ, forceOfInfection, Finset.mul_sum, Finset.sum_neg_distrib]
            _ ≤ _ := Finset.sum_le_sum fun j _ => hterm j
        have he := exp_pos (γ * s)
        nlinarith)
    intro s hs
    have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs
    simp only [mul_zero, exp_zero, one_mul] at this
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (exp_pos (γ * s)).le hle
    linarith
  -- `e^{γ s} I_i(s)` is nondecreasing
  have hmono := monotoneOn_Ici_of_hasDerivAt (a := 0) (g := fun s => exp (γ * s) * I s i)
    (g' := fun s => exp (γ * s) * γ * I s i + exp (γ * s) * field γ q R (I s) i)
    (fun s hs => by
      have h1 := ((hasDerivAt_id s).const_mul γ).exp
      simp only [mul_one] at h1
      exact h1.mul (hI.hasDerivAt_apply hs i))
    (fun s hs => by
      have hb := hbox s hs i
      have : 0 ≤ R i * Λ s * (1 - I s i) :=
        mul_nonneg (mul_nonneg (hR i).le (hΛpos s hs).le) (by linarith [hb.2])
      have he := exp_pos (γ * s)
      have hΛd : forceOfInfection q R (I s) = Λ s := rfl
      simp only [field, hΛd]
      have := mul_nonneg he.le (mul_nonneg hγ.le this)
      nlinarith)
  by_contra! hle
  have hti : I t i = 0 := le_antisymm hle (hbox t ht.le i).1
  -- then `I_i = 0` on `[0, t]`, but its derivative there is `γ R_i Λ > 0`
  have hzero : ∀ s ∈ Icc 0 t, I s i = 0 := by
    intro s hs
    have h1 := hmono (mem_Ici.2 hs.1) (mem_Ici.2 ht.le) hs.2
    simp only [hti, mul_zero] at h1
    have h2 := (hbox s hs.1 i).1
    have := mul_nonneg (exp_pos (γ * s)).le h2
    have h3 : exp (γ * s) * I s i = 0 := le_antisymm h1 this
    exact (mul_eq_zero.1 h3).resolve_left (exp_pos _).ne'
  -- the derivative at `t / 2` is zero
  have hmid : t / 2 ∈ Ioo 0 t := ⟨by linarith, by linarith⟩
  have hderiv := hI.hasDerivAt_apply (le_of_lt hmid.1) i
  have hloc : (fun s => I s i) =ᶠ[𝓝 (t / 2)] fun _ => (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with s hs
    exact hzero s (Ioo_subset_Icc_self hs)
  have hd0 := hderiv.unique ((hasDerivAt_const (t / 2) (0 : ℝ)).congr_of_eventuallyEq hloc)
  simp only [field, hzero (t / 2) (Ioo_subset_Icc_self hmid), sub_zero, mul_one] at hd0
  have := mul_pos (mul_pos hγ (hR i)) (hΛpos (t / 2) hmid.1.le)
  nlinarith

-- The decay rate of the largest ratio `r = I_j / I*_j ≥ 1`.
private theorem upper_rate {γ Rj Λs Ej Λ Ij r Rmin : ℝ} (hγ : 0 < γ) (hR : 0 < Rj) (hE : 0 < Ej)
    (hΛs : 0 < Λs) (hrel : Rj * Λs * (1 - Ej) = Ej) (hI : Ij = r * Ej) (hI1 : Ij ≤ 1)
    (hr1 : 1 ≤ r) (hΛ : Λ ≤ r * Λs) (hRmin : Rmin ≤ Rj) :
    γ * (Rj * Λ * (1 - Ij) - Ij) / Ej ≤ -(γ * Rmin * Λs) * (r - 1) := by
  have h1 : Rj * Λ * (1 - Ij) ≤ Rj * (r * Λs) * (1 - Ij) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ hR.le) (by linarith)
  have h2 : Rj * (r * Λs) * (1 - Ij) - Ij = -(r * Rj * (Λs * (r - 1) * Ej)) := by
    rw [hI]; linear_combination r * hrel
  have hpos : 0 ≤ Λs * (r - 1) * Ej := by
    have : 0 ≤ r - 1 := by linarith
    positivity
  have h3 : Rmin * (Λs * (r - 1) * Ej) ≤ r * Rj * (Λs * (r - 1) * Ej) := by
    refine mul_le_mul_of_nonneg_right ?_ hpos
    nlinarith
  rw [div_le_iff₀ hE]
  have h4 := mul_le_mul_of_nonneg_left (show Rj * Λ * (1 - Ij) - Ij ≤
    -(Rmin * (Λs * (r - 1) * Ej)) by linarith) hγ.le
  linarith [h4]

-- The growth rate of the smallest ratio `r = I_j / I*_j ∈ [m₀, 1]`.
private theorem lower_rate {γ Rj Λs Ej Λ Ij r Rmin m₀ : ℝ} (hγ : 0 < γ) (hR : 0 < Rj)
    (hE : 0 < Ej) (hΛs : 0 < Λs) (hrel : Rj * Λs * (1 - Ej) = Ej) (hI : Ij = r * Ej)
    (hI1 : Ij ≤ 1) (hr1 : r ≤ 1) (hrm : m₀ ≤ r) (hm₀ : 0 < m₀) (hΛ : r * Λs ≤ Λ)
    (hRmin : Rmin ≤ Rj) :
    γ * Rmin * Λs * m₀ * (1 - r) ≤ γ * (Rj * Λ * (1 - Ij) - Ij) / Ej := by
  have h1 : Rj * (r * Λs) * (1 - Ij) ≤ Rj * Λ * (1 - Ij) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ hR.le) (by linarith)
  have h2 : Rj * (r * Λs) * (1 - Ij) - Ij = r * Rj * (Λs * (1 - r) * Ej) := by
    rw [hI]; linear_combination r * hrel
  have hpos : 0 ≤ Λs * (1 - r) * Ej := by
    have : 0 ≤ 1 - r := by linarith
    positivity
  have h3 : Rmin * m₀ * (Λs * (1 - r) * Ej) ≤ r * Rj * (Λs * (1 - r) * Ej) := by
    refine mul_le_mul_of_nonneg_right ?_ hpos
    nlinarith
  rw [le_div_iff₀ hE]
  have h4 := mul_le_mul_of_nonneg_left (show Rmin * m₀ * (Λs * (1 - r) * Ej) ≤
    Rj * Λ * (1 - Ij) - Ij by linarith) hγ.le
  linarith [h4]

/-- **Convergence to the endemic equilibrium under proportionate mixing.** If the net reproduction
number `R_net` exceeds `1`, every solution starting in `[0, 1]^ι` other than the disease-free
state converges to the endemic prevalences.

Source: D. B. Cooney, D. H. Morris, S. A. Levin, D. I. Rubenstein and P. Romanczuk, "Social
dilemmas of sociality due to beneficial and costly contagion", PLoS Comput. Biol. 18(11) (2022),
e1010670, after Eq. (10), which cites H. W. Hethcote and J. A. Yorke for two groups. -/
theorem tendsto_endemicPrevalence (hγ : 0 < γ) (hq : ∀ i, 0 < q i) (hR : ∀ i, 0 < R i)
    (h1 : 1 < netReproductionNumber q R) (hI : IsSolution γ q R I)
    (h0 : ∀ i, I 0 i ∈ Set.Icc (0 : ℝ) 1) (hne : I 0 ≠ 0) :
    Tendsto I atTop (𝓝 (endemicPrevalence q R)) := by
  have hbox := fun s (hs : 0 ≤ s) j => hI.mem_Icc hγ.le hq hR h0 hs j
  set Λs := endemicForce q R with hΛs
  obtain ⟨hΛs0, -, -⟩ := endemicForce_spec hq hR h1
  set E := endemicPrevalence q R with hE
  have hE0 : ∀ i, 0 < E i := endemicPrevalence_pos hq hR h1
  have hrel : ∀ i, R i * Λs * (1 - E i) = E i := equilibrium_relation hq hR
  have hforceE : forceOfInfection q R E = Λs := forceOfInfection_endemicPrevalence hq hR
  set Rmin := Finset.univ.inf' Finset.univ_nonempty R with hRmin
  have hRmin0 : 0 < Rmin := (Finset.lt_inf'_iff _).2 fun i _ => hR i
  have hRmin_le : ∀ i, Rmin ≤ R i := fun i => Finset.inf'_le R (Finset.mem_univ i)
  -- ratios
  set r : ι → ℝ → ℝ := fun i s => I s i / E i with hr
  set r' : ι → ℝ → ℝ := fun i s => field γ q R (I s) i / E i with hr'
  have hrd : ∀ i s, 1 ≤ s → HasDerivAt (r i) (r' i s) s := fun i s hs =>
    (hI.hasDerivAt_apply (by linarith) i).div_const (E i)
  have hIr : ∀ i s, I s i = r i s * E i := fun i s => by
    simp only [r]; field_simp [(hE0 i).ne']
  -- the force of infection in terms of the ratios
  have hforce_le : ∀ s c, (∀ j, r j s ≤ c) → forceOfInfection q R (I s) ≤ c * Λs := by
    intro s c hc
    rw [← hforceE]
    simp only [forceOfInfection, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hIr j s]
    have hw := (contactWeight_pos hq hR j).le
    have := mul_le_mul_of_nonneg_right (hc j) (hE0 j).le
    nlinarith
  have hforce_ge : ∀ s c, (∀ j, c ≤ r j s) → c * Λs ≤ forceOfInfection q R (I s) := by
    intro s c hc
    rw [← hforceE]
    simp only [forceOfInfection, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [hIr j s]
    have hw := (contactWeight_pos hq hR j).le
    have := mul_le_mul_of_nonneg_right (hc j) (hE0 j).le
    nlinarith
  -- the field at an index, in terms of the ratio and the force of infection
  -- all groups are infected at time 1
  have hpos1 : ∀ i, 0 < I 1 i := fun i => pos_of_ne_zero hγ hq hR hI h0 hne one_pos i
  set m₁ := Finset.univ.inf' Finset.univ_nonempty (fun j => r j 1) with hm₁
  have hm₁0 : 0 < m₁ := (Finset.lt_inf'_iff _).2 fun j _ => div_pos (hpos1 j) (hE0 j)
  set m₀ := min m₁ 1 / 2 with hm₀
  have hm₀0 : 0 < m₀ := by rw [hm₀]; positivity
  set M₁ := Finset.univ.sup' Finset.univ_nonempty (fun j => r j 1) with hM₁
  set C := max (M₁ - 1) 0 with hC
  set C' := max (1 - m₁) 0 with hC'
  set κ := γ * Rmin * Λs with hκ
  have hκ0 : 0 < κ := by positivity
  set κ' := γ * Rmin * Λs * m₀ with hκ'
  have hκ'0 : 0 < κ' := by positivity
  -- upper bound on the ratios
  have hupper : ∀ s, 1 ≤ s → ∀ ε, 0 < ε → ∀ i, r i s ≤ 1 + ε + C * exp (-κ * (s - 1)) := by
    intro s hs ε hε i
    refine (Finset.le_sup' (fun j => r j s) (Finset.mem_univ i)).trans ?_
    refine sup'_le_barrier hκ0 hε (le_max_right _ _) hrd ?_ ?_ hs
    · have := le_max_left (M₁ - 1) 0
      linarith
    · rintro x hx j hjmax hj1 -
      have hM : ∀ k, r k x ≤ r j x := fun k =>
        hjmax ▸ Finset.le_sup' (fun k => r k x) (Finset.mem_univ k)
      exact upper_rate hγ (hR j) (hE0 j) hΛs0 (hrel j) (hIr j x) (hbox x (by linarith) j).2
        (by linarith) (hforce_le x (r j x) hM) (hRmin_le j)
  -- lower bound on the ratios, through the maximum of their negatives
  have h1C : 1 - C' = 2 * m₀ := by
    rw [hC', hm₀]
    rcases le_total m₁ 1 with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]; ring
    · rw [max_eq_right (by linarith), min_eq_right h]; ring
  have hlower : ∀ s, 1 ≤ s → ∀ ε, 0 < ε → ε ≤ m₀ → ∀ i,
      -r i s ≤ -1 + ε + C' * exp (-κ' * (s - 1)) := by
    intro s hs ε hε hεm i
    refine (Finset.le_sup' (fun j => -r j s) (Finset.mem_univ i)).trans ?_
    refine sup'_le_barrier (g := fun j t => -r j t) (g' := fun j t => -r' j t) hκ'0 hε
      (le_max_right _ _) (fun j t ht => (hrd j t ht).neg) ?_ ?_ hs
    · rw [Finset.sup'_le_iff]
      intro j _
      have hmj : m₁ ≤ r j 1 := Finset.inf'_le (fun j => r j 1) (Finset.mem_univ j)
      have := le_max_left (1 - m₁) 0
      linarith
    · rintro x hx j hjmax hj1 hj2
      have hm : ∀ k, r j x ≤ r k x := fun k => by
        have := Finset.le_sup' (fun k => -r k x) (Finset.mem_univ k)
        rw [← hjmax] at this
        linarith
      have hr'j : r' j x =
          γ * (R j * forceOfInfection q R (I x) * (1 - I x j) - I x j) / E j := rfl
      have := lower_rate hγ (hR j) (hE0 j) hΛs0 (hrel j) (hIr j x) (hbox x (by linarith) j).2
        (by linarith) (by linarith) hm₀0 (hforce_ge x (r j x) hm) (hRmin_le j)
      rw [← hr'j, ← hΛs] at this
      change -r' j x ≤ -κ' * (-r j x - -1)
      rw [hκ']
      linarith
  -- squeeze
  have hlim : ∀ i, Tendsto (r i) atTop (𝓝 1) := by
    intro i
    have hup : ∀ s, 1 ≤ s → r i s ≤ 1 + C * exp (-κ * (s - 1)) := by
      intro s hs
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hupper s hs ε hε i
      linarith
    have hlo : ∀ s, 1 ≤ s → 1 - C' * exp (-κ' * (s - 1)) ≤ r i s := by
      intro s hs
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have := hlower s hs (min ε m₀) (lt_min hε hm₀0) (min_le_right _ _) i
      have := min_le_left ε m₀
      linarith
    have hdecay : ∀ k : ℝ, 0 < k → Tendsto (fun s => exp (-k * (s - 1))) atTop (𝓝 0) := by
      intro k hk
      have : Tendsto (fun s : ℝ => k * (s - 1)) atTop atTop :=
        (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_mul_atTop hk
      have := Real.tendsto_exp_neg_atTop_nhds_zero.comp this
      refine this.congr fun s => ?_
      simp only [Function.comp_apply, neg_mul]
    have hU : Tendsto (fun s => 1 + C * exp (-κ * (s - 1))) atTop (𝓝 1) := by
      simpa using ((hdecay κ hκ0).const_mul C).const_add 1
    have hL : Tendsto (fun s => 1 - C' * exp (-κ' * (s - 1))) atTop (𝓝 1) := by
      simpa using ((hdecay κ' hκ'0).const_mul C').const_sub 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU
      (eventually_atTop.2 ⟨1, hlo⟩) (eventually_atTop.2 ⟨1, hup⟩)
  refine tendsto_pi_nhds.2 fun i => ?_
  have := (hlim i).mul_const (E i)
  rw [one_mul] at this
  refine this.congr fun s => ?_
  rw [hIr i s]

end Endemic

end Domains.Biology.Epidemiology.ProportionateMixingSIS
