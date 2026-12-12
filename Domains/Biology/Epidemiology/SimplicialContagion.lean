/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SIS
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Continuous
import Mathlib.Topology.Neighborhoods
import Mathlib.Topology.NhdsWithin

/-!
# Simplicial contagion and its homogeneous mean-field equation

On a simplicial complex with `N` vertices, the simplicial contagion model of order `D`
infects susceptible vertices through infectious faces (`infectionProbability`) and recovers
infectives (`recoveryProbability`). Under homogeneous mixing (the product Bernoulli law with
common marginal `ρ(t)`), the expected empirical density (`density`) is `ρ(t)` and the
first-moment balance (`microscopicDrift`) closes to the mean-field vector field (`meanField`)
`r ↦ -μ r + ∑_{ω=1}^{D} β_ω ⟨k_ω⟩ r^ω (1 - r)`, where `⟨k_ω⟩` is the average generalized
degree (`averageDegree`) counting incident `ω`-simplices (`incidentSimplices`,
`generalizedDegree`). For `D = 1` the density solves the SIS system
(`MathlibExt.Biology.Epidemiology.SIS.IsSolution`) with population `1` and transmission
`a = β₁⟨k₁⟩`; when `a ≠ 0` the equilibria are `0` and `1 - μ/a`, and the latter lies
in `(0, 1]` exactly when `μ < a`, with the threshold at `a/μ = 1`.

## Main results

* `mean_field_equation`: expected density, mean-field derivative, and the `D = 1`
  reduction to SIS with equilibria and threshold.

## References

* I. Iacopini, G. Petri, A. Barrat and V. Latora, "Simplicial models of social
  contagion", Nature Communications 10 (2019), Results ("The contagion model", "Mean field
  approach"), Eq. (1), https://doi.org/10.1038/s41467-019-10431-6.
-/

@[expose] public section

namespace WantedExt.Biology.SimplicialContagionWanted

open Set Filter
open scoped BigOperators Topology

/-- The incident `ω`-simplices have `ω + 1` vertices. Mathlib omits the empty face. -/
noncomputable def incidentSimplices {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (ω : ℕ) (i : Fin N) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter (fun σ => σ ∈ K ∧ σ.card = ω + 1 ∧ i ∈ σ)

/-- The generalized degree counts incident simplices of the specified dimension. -/
noncomputable def generalizedDegree {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (ω : ℕ) (i : Fin N) : ℕ :=
  (incidentSimplices K ω i).card

/-- The average generalized degree over the `N` vertices. -/
noncomputable def averageDegree {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (ω : ℕ) : ℝ :=
  (∑ i : Fin N, (generalizedDegree K ω i : ℝ)) / N

/-- The probability that the vertex `i` is infected through the face `σ`: `β (σ.card - 1)`,
that is `β_ω` for the dimension `ω = σ.card - 1` of `σ`, when `σ ∈ K`, `2 ≤ σ.card ≤ D + 1`,
`i ∈ σ`, `i` is susceptible and every other vertex of `σ` is infectious, and `0` otherwise.
This is a channel probability, rather than the combined probability of all channels. -/
noncomputable def infectionProbability {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (β : ℕ → ℝ) (x : Fin N → Bool) (i : Fin N) (σ : Finset (Fin N)) : ℝ := by
  classical
  exact if σ ∈ K ∧ 2 ≤ σ.card ∧ σ.card ≤ D + 1 ∧ i ∈ σ ∧ x i = false ∧
      (∀ j ∈ σ.erase i, x j = true) then β (σ.card - 1) else 0

/-- Infectious vertices recover to susceptibility with probability `μ`. -/
noncomputable def recoveryProbability {N : ℕ} (μ : ℝ) (x : Fin N → Bool)
    (i : Fin N) : ℝ :=
  if x i then μ else 0

/-- The empirical infectious density of a binary configuration. -/
noncomputable def density {N : ℕ} (x : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, if x i then (1 : ℝ) else 0) / N

/-- The additive infection/recovery balance used in the continuous-time mean-field closure:
the average over the `N` vertices `i` of
`(∑_σ infectionProbability K D β x i σ) - recoveryProbability μ x i`, with `σ` running over
all faces. -/
noncomputable def microscopicDrift {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (β : ℕ → ℝ) (μ : ℝ) (x : Fin N → Bool) : ℝ :=
  (∑ i : Fin N, ((∑ σ : Finset (Fin N), infectionProbability K D β x i σ) -
    recoveryProbability μ x i)) / N

/-- The homogeneous mean-field vector field `r ↦ -μ r + ∑_{ω=1}^{D} β_ω ⟨k_ω⟩ r^ω (1 - r)`,
where `β_ω = β ω` and `⟨k_ω⟩ = averageDegree K ω`. -/
noncomputable def meanField {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (β : ℕ → ℝ) (μ r : ℝ) : ℝ :=
  -μ * r + ∑ ω ∈ Finset.Icc 1 D, β ω * averageDegree K ω * r ^ ω * (1 - r)

/-- A Bernoulli marginal sums to one. -/
private theorem sum_bern_single {r : ℝ} :
    (∑ b : Bool, (if b then r else 1 - r)) = 1 := by
  simp

/-- A Bernoulli marginal times the infected indicator is `r`. -/
private theorem sum_bern_true {r : ℝ} :
    (∑ b : Bool, (if b then r else 1 - r) * (if b then (1 : ℝ) else 0)) = r := by
  simp

/-- A Bernoulli marginal times the susceptible indicator is `1 - r`. -/
private theorem sum_bern_false {r : ℝ} :
    (∑ b : Bool, (if b then r else 1 - r) * (if b = false then (1 : ℝ) else 0))
      = 1 - r := by
  simp

/-- Expected value of a single-site infected indicator under the product law. -/
private theorem expected_singleton {N : ℕ} (r c : ℝ) (i₀ : Fin N) :
    (∑ x : Fin N → Bool, (∏ i, (if x i then r else 1 - r)) * (if x i₀ then c else 0))
      = c * r := by
  classical
  have hfactor : ∀ x : Fin N → Bool,
      (∏ i, (if x i then r else 1 - r)) * (if x i₀ then c else 0)
        = c * ∏ i, ((if x i then r else 1 - r) *
          (if i₀ = i then (if x i then (1 : ℝ) else 0) else 1)) := by
    intro x
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq _ _ _,
      ite_eq_left (Finset.mem_univ i₀)]
    by_cases hx : x i₀ = true <;> simp [hx]; ring
  have hsum : ∀ i : Fin N, (∑ b : Bool, ((if b then r else 1 - r) *
      (if i₀ = i then (if b then (1 : ℝ) else 0) else 1))) = (if i₀ = i then r else 1) := by
    intro i
    by_cases hi : i₀ = i
    · simp only [ite_eq_left hi]; exact sum_bern_true
    · simp only [ite_eq_right hi, mul_one]; exact sum_bern_single
  have hfac := (Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
    ((if b then r else 1 - r) * (if i₀ = i then (if b then (1 : ℝ) else 0) else 1)))).symm
  simp only [hfactor]
  rw [← Finset.mul_sum]
  congr 1
  calc (∑ x : Fin N → Bool, ∏ i, ((if x i then r else 1 - r) *
          (if i₀ = i then (if x i then (1 : ℝ) else 0) else 1)))
        = ∏ i, ∑ (b : Bool), ((if b then r else 1 - r) *
          (if i₀ = i then (if b then (1 : ℝ) else 0) else 1)) := hfac
      _ = ∏ i, (if i₀ = i then r else 1) :=
        Finset.prod_congr rfl (fun i _ => hsum i)
      _ = r := by rw [Finset.prod_ite_eq _ _ _, ite_eq_left (Finset.mem_univ i₀)]

/-- Expected value of an infection-channel indicator: vertex `i` susceptible while every
other vertex of `σ` is infectious. -/
private theorem expected_channel {N : ℕ} (r c : ℝ) (i : Fin N) (σ : Finset (Fin N))
    (hi : i ∈ σ) :
    (∑ x : Fin N → Bool, (∏ j, (if x j then r else 1 - r)) *
      (if (x i = false ∧ ∀ j ∈ σ.erase i, x j = true) then c else 0))
      = c * ((1 - r) * r ^ (σ.card - 1)) := by
  classical
  have hfactor : ∀ x : Fin N → Bool,
      (∏ j, (if x j then r else 1 - r)) *
        (if (x i = false ∧ ∀ j ∈ σ.erase i, x j = true) then c else 0)
      = c * ∏ j, ((if x j then r else 1 - r) *
        (if j ∈ σ then (if j = i then (if x j = false then (1 : ℝ) else 0)
          else (if x j = true then (1 : ℝ) else 0)) else 1)) := by
    intro x
    have hprod : (∏ j : Fin N, (if j ∈ σ then (if j = i then (if x j = false then (1 : ℝ) else 0)
        else (if x j = true then (1 : ℝ) else 0)) else 1))
        = (if (x i = false ∧ ∀ j ∈ σ.erase i, x j = true) then 1 else 0) := by
      rw [← Finset.prod_filter]
      have hfil : Finset.univ.filter (fun j => j ∈ σ) = σ := by ext j; simp
      rw [hfil]
      by_cases hX : (x i = false ∧ ∀ j ∈ σ.erase i, x j = true)
      · rw [ite_eq_left hX]
        refine Finset.prod_eq_one (fun j hj => ?_)
        by_cases hji : j = i
        · simp [hji, hX.1]
        · have hj2 : j ∈ σ.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
          simp [hji, hX.2 j hj2]
      · rw [ite_eq_right hX]
        push Not at hX
        by_cases h1 : x i = false
        · obtain ⟨j, hj2, hne⟩ := hX h1
          exact Finset.prod_eq_zero (Finset.mem_of_mem_erase hj2)
            (by simp [Finset.ne_of_mem_erase hj2, hne])
        · exact Finset.prod_eq_zero hi (by simp [h1])
    rw [Finset.prod_mul_distrib, hprod]
    by_cases hX : (x i = false ∧ ∀ j ∈ σ.erase i, x j = true)
    · rw [ite_eq_left hX, ite_eq_left hX]; ring
    · rw [ite_eq_right hX, ite_eq_right hX]; ring
  have hsum : ∀ j : Fin N, (∑ b : Bool, ((if b then r else 1 - r) *
      (if j ∈ σ then (if j = i then (if b = false then (1 : ℝ) else 0)
        else (if b = true then (1 : ℝ) else 0)) else 1)))
      = (if j ∈ σ then (if j = i then 1 - r else r) else 1) := by
    intro j
    by_cases hj : j ∈ σ
    · simp only [ite_eq_left hj]
      by_cases hji : j = i
      · simp only [ite_eq_left hji]; exact sum_bern_false
      · simp only [ite_eq_right hji]; exact sum_bern_true
    · simp only [ite_eq_right hj, mul_one]; exact sum_bern_single
  have hfac := (Fintype.prod_sum (fun (j : Fin N) (b : Bool) =>
    ((if b then r else 1 - r) * (if j ∈ σ then (if j = i then (if b = false then (1 : ℝ) else 0)
      else (if b = true then (1 : ℝ) else 0)) else 1)))).symm
  have hsplit : (∏ j : Fin N, (if j ∈ σ then (if j = i then 1 - r else r) else 1))
      = (1 - r) * r ^ (σ.card - 1) := by
    rw [← Finset.prod_filter]
    have hfil : Finset.univ.filter (fun j => j ∈ σ) = σ := by ext j; simp
    rw [hfil, ← Finset.mul_prod_erase σ _ hi]
    have hGi : (if i = i then 1 - r else r) = 1 - r := ite_eq_left rfl
    have hGe : (∏ j ∈ σ.erase i, (if j = i then 1 - r else r)) = r ^ (σ.card - 1) := by
      have hcon : (∏ j ∈ σ.erase i, (if j = i then 1 - r else r)) = ∏ j ∈ σ.erase i, r :=
        Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj))
      rw [hcon, Finset.prod_const, Finset.card_erase_of_mem hi]
    rw [hGi, hGe]
  simp only [hfactor]
  rw [← Finset.mul_sum]
  congr 1
  calc (∑ x : Fin N → Bool, ∏ j, ((if x j then r else 1 - r) *
          (if j ∈ σ then (if j = i then (if x j = false then (1 : ℝ) else 0)
            else (if x j = true then (1 : ℝ) else 0)) else 1)))
        = ∏ j, ∑ (b : Bool), ((if b then r else 1 - r) *
          (if j ∈ σ then (if j = i then (if b = false then (1 : ℝ) else 0)
            else (if b = true then (1 : ℝ) else 0)) else 1)) := hfac
      _ = ∏ j, (if j ∈ σ then (if j = i then 1 - r else r) else 1) :=
        Finset.prod_congr rfl (fun j _ => hsum j)
      _ = (1 - r) * r ^ (σ.card - 1) := hsplit

/-- The expected empirical density under the product law is the marginal. -/
private theorem expected_density {N : ℕ} (hN : 0 < N) (ρ : ℝ → ℝ)
    (law : ℝ → (Fin N → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin N → Bool,
      law t x = ∏ i : Fin N, if x i then ρ t else 1 - ρ t)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ x : Fin N → Bool, law t x * density x) = ρ t := by
  classical
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hterm : ∀ x : Fin N → Bool, law t x * density x
      = (∑ i : Fin N, (∏ j : Fin N, (if x j then ρ t else 1 - ρ t)) *
        (if x i then (1 : ℝ) else 0)) / N := by
    intro x
    simp only [density, hmixing t ht x, ← mul_div_assoc, Finset.mul_sum]
  calc (∑ x : Fin N → Bool, law t x * density x)
        = ∑ x : Fin N → Bool, (∑ i : Fin N, (∏ j : Fin N, (if x j then ρ t else 1 - ρ t)) *
          (if x i then (1 : ℝ) else 0)) / N :=
        Finset.sum_congr rfl (fun x _ => hterm x)
      _ = (∑ i : Fin N, ∑ x : Fin N → Bool, (∏ j : Fin N, (if x j then ρ t else 1 - ρ t)) *
          (if x i then (1 : ℝ) else 0)) / N := by
        rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ i : Fin N, ρ t) / N := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [expected_singleton (ρ t) 1 i]; ring
      _ = ρ t := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hN'

/-- The expected recovery drain at one vertex. -/
private theorem expected_recovery {N : ℕ} (ρ : ℝ → ℝ) (μ : ℝ)
    (law : ℝ → (Fin N → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin N → Bool,
      law t x = ∏ i : Fin N, if x i then ρ t else 1 - ρ t)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    (∑ x : Fin N → Bool, law t x * recoveryProbability μ x i) = ρ t * μ := by
  classical
  have hterm : ∀ x : Fin N → Bool, law t x * recoveryProbability μ x i
      = (∏ j : Fin N, (if x j then ρ t else 1 - ρ t)) * (if x i then μ else 0) := by
    intro x
    simp only [recoveryProbability, hmixing t ht x]
  simp only [hterm]
  rw [expected_singleton (ρ t) μ i]; ring

open scoped Classical in
/-- The expected infection inflow through one face. -/
private theorem expected_face {N : ℕ} (K : AbstractSimplicialComplex (Fin N)) (D : ℕ)
    (β : ℕ → ℝ) (ρ : ℝ → ℝ) (law : ℝ → (Fin N → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin N → Bool,
      law t x = ∏ i : Fin N, if x i then ρ t else 1 - ρ t)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) (σ : Finset (Fin N)) :
    (∑ x : Fin N → Bool, law t x * infectionProbability K D β x i σ)
      = (if (σ ∈ K ∧ 2 ≤ σ.card ∧ σ.card ≤ D + 1 ∧ i ∈ σ)
        then β (σ.card - 1) * ((1 - ρ t) * ρ t ^ (σ.card - 1)) else 0) := by
  classical
  by_cases hC : (σ ∈ K ∧ 2 ≤ σ.card ∧ σ.card ≤ D + 1 ∧ i ∈ σ)
  · rw [ite_eq_left hC]
    obtain ⟨hK, h2, hD1, hi⟩ := hC
    have hIx : ∀ x : Fin N → Bool, infectionProbability K D β x i σ
        = (if (x i = false ∧ ∀ j ∈ σ.erase i, x j = true) then β (σ.card - 1) else 0) := by
      intro x
      simp only [infectionProbability]
      by_cases hX : (x i = false ∧ ∀ j ∈ σ.erase i, x j = true)
      · rw [ite_eq_left hX, ite_eq_left ⟨hK, h2, hD1, hi, hX.1, hX.2⟩]
      · rw [ite_eq_right hX,
          ite_eq_right (fun h => hX ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)]
    have hterm : ∀ x : Fin N → Bool, law t x * infectionProbability K D β x i σ
        = (∏ j : Fin N, (if x j then ρ t else 1 - ρ t)) *
          (if (x i = false ∧ ∀ j ∈ σ.erase i, x j = true) then β (σ.card - 1) else 0) := by
      intro x
      simp only [hIx x, hmixing t ht x]
    simp only [hterm]
    exact expected_channel (ρ t) (β (σ.card - 1)) i σ hi
  · rw [ite_eq_right hC]
    have h0 : ∀ x : Fin N → Bool, law t x * infectionProbability K D β x i σ = 0 := by
      intro x
      simp only [infectionProbability]
      rw [ite_eq_right (fun h => hC ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩), mul_zero]
    simp only [h0, Finset.sum_const_zero]

/-- Summing the face contributions over all faces groups them by dimension. -/
private theorem sum_faces_eq {N : ℕ} (K : AbstractSimplicialComplex (Fin N)) (D : ℕ)
    (β : ℕ → ℝ) (ρ : ℝ → ℝ) (law : ℝ → (Fin N → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin N → Bool,
      law t x = ∏ i : Fin N, if x i then ρ t else 1 - ρ t)
    (t : ℝ) (ht : 0 ≤ t) (i : Fin N) :
    (∑ σ : Finset (Fin N), ∑ x : Fin N → Bool, law t x * infectionProbability K D β x i σ)
      = ∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) * generalizedDegree K ω i := by
  classical
  have hσ : ∀ σ : Finset (Fin N),
      (∑ x : Fin N → Bool, law t x * infectionProbability K D β x i σ)
        = (if (σ ∈ K ∧ 2 ≤ σ.card ∧ σ.card ≤ D + 1 ∧ i ∈ σ)
          then β (σ.card - 1) * ((1 - ρ t) * ρ t ^ (σ.card - 1)) else 0) :=
    fun σ => expected_face K D β ρ law hmixing t ht i σ
  have hunion : Finset.univ.filter (fun σ => σ ∈ K ∧ 2 ≤ σ.card ∧ σ.card ≤ D + 1 ∧ i ∈ σ)
      = (Finset.Icc 1 D).biUnion (fun ω => incidentSimplices K ω i) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · intro h
      obtain ⟨hK, h2, hD1, hi⟩ := h
      refine ⟨σ.card - 1, ⟨?_, ?_⟩, ?_⟩
      · omega
      · omega
      · simp only [incidentSimplices, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hK, by omega, hi⟩
    · intro h
      obtain ⟨ω, ⟨h1, hD⟩, hmem⟩ := h
      simp only [incidentSimplices, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      obtain ⟨hK, hcard, hi⟩ := hmem
      exact ⟨hK, by omega, by omega, hi⟩
  have hdisj : (↑(Finset.Icc 1 D) : Set ℕ).PairwiseDisjoint
      (fun ω => incidentSimplices K ω i) := by
    intro ω hω ω' hω' hne
    simp only [Finset.disjoint_left]
    intro σ hσ hσ'
    simp only [incidentSimplices, Finset.mem_filter, Finset.mem_univ, true_and] at hσ hσ'
    obtain ⟨-, hcard, -⟩ := hσ
    obtain ⟨-, hcard', -⟩ := hσ'
    omega
  have hω : ∀ ω ∈ Finset.Icc 1 D,
      (∑ σ ∈ incidentSimplices K ω i, β (σ.card - 1) * ((1 - ρ t) * ρ t ^ (σ.card - 1)))
        = β ω * ((1 - ρ t) * ρ t ^ ω) * generalizedDegree K ω i := by
    intro ω hω
    have hconst : ∀ σ ∈ incidentSimplices K ω i,
        β (σ.card - 1) * ((1 - ρ t) * ρ t ^ (σ.card - 1))
          = β ω * ((1 - ρ t) * ρ t ^ ω) := by
      intro σ hσ
      simp only [incidentSimplices, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      obtain ⟨-, hcard, -⟩ := hσ
      have hω1 : ω + 1 - 1 = ω := by omega
      rw [hcard, hω1]
    calc (∑ σ ∈ incidentSimplices K ω i, β (σ.card - 1) * ((1 - ρ t) * ρ t ^ (σ.card - 1)))
          = ∑ σ ∈ incidentSimplices K ω i, β ω * ((1 - ρ t) * ρ t ^ ω) :=
          Finset.sum_congr rfl hconst
        _ = β ω * ((1 - ρ t) * ρ t ^ ω) * generalizedDegree K ω i := by
          rw [Finset.sum_const, nsmul_eq_mul]
          simp only [generalizedDegree]; ring
  simp only [hσ]
  rw [← Finset.sum_filter, hunion, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl (fun ω hmem => hω ω hmem)

/-- The expected microscopic drift equals the mean-field vector field. -/
private theorem drift_eq {N : ℕ} (K : AbstractSimplicialComplex (Fin N)) (D : ℕ)
    (β : ℕ → ℝ) (μ : ℝ) (hN : 0 < N) (ρ : ℝ → ℝ)
    (law : ℝ → (Fin N → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin N → Bool,
      law t x = ∏ i : Fin N, if x i then ρ t else 1 - ρ t)
    (t : ℝ) (ht : 0 ≤ t) :
    (∑ x : Fin N → Bool, law t x * microscopicDrift K D β μ x)
      = -μ * ρ t + ∑ ω ∈ Finset.Icc 1 D, β ω * averageDegree K ω * ρ t ^ ω * (1 - ρ t) := by
  classical
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hN
  have hexpand : ∀ x : Fin N → Bool, law t x * microscopicDrift K D β μ x
      = (∑ i : Fin N, ((∑ σ : Finset (Fin N), law t x * infectionProbability K D β x i σ)
        - law t x * recoveryProbability μ x i)) / N := by
    intro x
    simp only [microscopicDrift, ← mul_div_assoc, Finset.mul_sum, mul_sub]
  have hinf : ∀ i : Fin N, (∑ x : Fin N → Bool, ∑ σ : Finset (Fin N),
      law t x * infectionProbability K D β x i σ)
      = ∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) * generalizedDegree K ω i := by
    intro i
    rw [Finset.sum_comm]
    exact sum_faces_eq K D β ρ law hmixing t ht i
  have hrec : ∀ i : Fin N, (∑ x : Fin N → Bool, law t x * recoveryProbability μ x i)
      = ρ t * μ :=
    fun i => expected_recovery ρ μ law hmixing t ht i
  have hsumI : (∑ i : Fin N, ∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) *
        (generalizedDegree K ω i : ℝ)) / N
      = ∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) * averageDegree K ω := by
    have h1 : (∑ i : Fin N, ∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) *
        (generalizedDegree K ω i : ℝ))
        = ∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) *
          (∑ i : Fin N, (generalizedDegree K ω i : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun ω _ => ?_)
      rw [← Finset.mul_sum]
    rw [h1, Finset.sum_div]
    refine Finset.sum_congr rfl (fun ω hω => ?_)
    simp only [mul_div_assoc, averageDegree]
  calc (∑ x : Fin N → Bool, law t x * microscopicDrift K D β μ x)
        = (∑ i : Fin N, ((∑ x : Fin N → Bool, ∑ σ : Finset (Fin N),
            law t x * infectionProbability K D β x i σ)
          - (∑ x : Fin N → Bool, law t x * recoveryProbability μ x i))) / N := by
        simp only [hexpand]
        rw [← Finset.sum_div, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_sub_distrib]
      _ = (∑ i : Fin N, ((∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) *
            (generalizedDegree K ω i : ℝ)) - ρ t * μ)) / N := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hinf i, hrec i]
      _ = (∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) * averageDegree K ω)
          - ρ t * μ := by
        rw [Finset.sum_sub_distrib, sub_div, hsumI]
        congr 1
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel_left₀ _ hN'
      _ = -μ * ρ t + ∑ ω ∈ Finset.Icc 1 D, β ω * averageDegree K ω * ρ t ^ ω * (1 - ρ t) := by
        have hsumEq : (∑ ω ∈ Finset.Icc 1 D, β ω * ((1 - ρ t) * ρ t ^ ω) * averageDegree K ω)
            = ∑ ω ∈ Finset.Icc 1 D, β ω * averageDegree K ω * ρ t ^ ω * (1 - ρ t) :=
          Finset.sum_congr rfl (fun ω _ => by ring)
        rw [hsumEq]; ring

/-- **Simplicial contagion and its homogeneous mean-field equation.** On a complex with
`N` vertices, `1 ≤ D ≤ N - 1`, `β₁, …, β_D ∈ [0, 1]` and `μ ∈ (0, 1]`, the channels are
`infectionProbability` and `recoveryProbability`. All nonempty faces are retained, so
infectious subsets also transmit through their positive-dimensional faces; at `D = 2`,
`β 1` and `β 2` are the usual `β` and `β_Δ`.

The homogeneous independence closure is the product Bernoulli law `hmixing` with common
infectious marginal `ρ(t)`. Its expected empirical density is `ρ(t)`. The first-moment
balance `hbalance`, using the additive channel parameters in the source's continuous-time
mean-field approximation, gives
`ρ' = -μρ + ∑ ω ∈ Icc 1 D, β ω ⟨k_ω⟩ ρ^ω (1 - ρ)`.
This closure concerns the averaged density, not differentiability of binary sample paths.

For `D = 1` only edges transmit and the density solves the existing SIS system with
population `1` and effective transmission `a = β₁⟨k₁⟩`. The equilibria are `0` and
`1 - μ/a` when `a ≠ 0`; the latter is positive and physically admissible precisely above
`a/μ = 1`. The disease-free slope changes sign at this threshold, and the endemic branch
approaches zero continuously from above. The nonzero denominator and admissibility
conditions make explicit the conditions implicit in the source's equilibrium formula.

Source: I. Iacopini, G. Petri, A. Barrat and V. Latora, "Simplicial models of social
contagion", Nature Communications 10 (2019), Results ("The contagion model", "Mean field
approach"), Eq. (1), https://doi.org/10.1038/s41467-019-10431-6. -/
public theorem mean_field_equation {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (D : ℕ) (hD : 1 ≤ D) (hDN : D ≤ N - 1) (hN : 0 < N)
    (β : ℕ → ℝ) (hβ : ∀ ω ∈ Finset.Icc 1 D, β ω ∈ Icc 0 1)
    (μ : ℝ) (hμ : μ ∈ Ioc 0 1)
    (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → ρ t ∈ Icc 0 1)
    (law : ℝ → (Fin N → Bool) → ℝ)
    (hmixing : ∀ t, 0 ≤ t → ∀ x : Fin N → Bool,
      law t x = ∏ i : Fin N, if x i then ρ t else 1 - ρ t)
    (hbalance : ∀ t, 0 ≤ t →
      HasDerivAt ρ (∑ x : Fin N → Bool, law t x * microscopicDrift K D β μ x) t) :
    (∀ t, 0 ≤ t → (∑ x : Fin N → Bool, law t x * density x) = ρ t) ∧
    (∀ t, 0 ≤ t → HasDerivAt ρ
      (-μ * ρ t + ∑ ω ∈ Finset.Icc 1 D,
        β ω * averageDegree K ω * ρ t ^ ω * (1 - ρ t)) t) ∧
    (D = 1 →
      let a := β 1 * averageDegree K 1
      MathlibExt.Biology.Epidemiology.SIS.IsSolution a μ 1 (fun t => 1 - ρ t) ρ ∧
      meanField K 1 β μ 0 = 0 ∧
      (a ≠ 0 → ∀ r : ℝ, meanField K 1 β μ r = 0 ↔ r = 0 ∨ r = 1 - μ / a) ∧
      (∀ r ∈ Ioc 0 1, meanField K 1 β μ r = 0 ↔ μ < a ∧ r = 1 - μ / a) ∧
      HasDerivAt (meanField K 1 β μ) (a - μ) 0 ∧
      (0 < a - μ ↔ 1 < a / μ) ∧
      (a - μ = 0 ↔ a / μ = 1) ∧
      Tendsto (fun b : ℝ => 1 - μ / b) (𝓝[>] μ) (𝓝 0))
    := by
  classical
  -- The identities below are algebraic in `ρ t` given `hmixing` and `hbalance`;
  -- `hρ` records the physical range but is not needed to derive them.
  have _phys := hρ
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact expected_density hN ρ law hmixing t ht
  · intro t ht
    exact (hbalance t ht).congr_deriv (drift_eq K D β μ hN ρ law hmixing t ht)
  · intro hD1
    subst hD1
    have hμpos : 0 < μ := hμ.1
    have hμne : μ ≠ 0 := ne_of_gt hμpos
    have hβ1 : β 1 ∈ Icc (0 : ℝ) 1 := hβ 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    have havg1 : 0 ≤ averageDegree K 1 := by
      simp only [averageDegree]
      exact div_nonneg (Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := Finset.Icc_self 1
    intro a
    have ha : a = β 1 * averageDegree K 1 := rfl
    have ha0nonneg : 0 ≤ a := by rw [ha]; exact mul_nonneg hβ1.1 havg1
    have hMF : ∀ r : ℝ, meanField K 1 β μ r = r * (a - μ - a * r) := by
      intro r
      simp only [meanField, hIcc, Finset.sum_singleton]
      rw [ha]; ring
    have hchar : a ≠ 0 → ∀ r : ℝ, meanField K 1 β μ r = 0 ↔ r = 0 ∨ r = 1 - μ / a := by
      intro ha0 r
      have hcancel : a * (μ / a) = μ := by
        rw [← mul_div_assoc]; exact mul_div_cancel_left₀ μ ha0
      rw [hMF r, mul_eq_zero]
      constructor
      · intro h
        rcases h with h0 | h1
        · exact Or.inl h0
        · have hthis : a * r = a - μ := by linarith
          have hrw : r = (a - μ) / a := by
            rw [← hthis]
            exact (mul_div_cancel_left₀ r ha0).symm
          have hr : r = 1 - μ / a := by rw [hrw, sub_div, div_self ha0]
          exact Or.inr hr
      · intro h
        rcases h with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (by rw [h1, mul_sub, mul_one, hcancel, sub_self])
    have hmf : ∀ t : ℝ, 0 ≤ t → HasDerivAt ρ (-μ * ρ t + a * ρ t * (1 - ρ t)) t := by
      intro t ht
      have h2 := (hbalance t ht).congr_deriv (drift_eq K 1 β μ hN ρ law hmixing t ht)
      have hcollapse : (∑ ω ∈ Finset.Icc 1 1, β ω * averageDegree K ω * ρ t ^ ω * (1 - ρ t))
          = a * ρ t * (1 - ρ t) := by
        rw [hIcc, Finset.sum_singleton, ha]; ring
      rw [hcollapse] at h2
      exact h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have hS := (hasDerivAt_const t (1 : ℝ)).sub (hmf t ht)
        refine hS.congr_deriv ?_
        ring
      · refine (hmf t ht).congr_deriv ?_
        ring
    · have h01 : (0 : ℝ) ^ 1 = 0 := pow_one 0
      simp only [meanField, hIcc, Finset.sum_singleton, h01]
      ring
    · exact hchar
    · intro r hr
      obtain ⟨hr0, -⟩ := Set.mem_Ioc.mp hr
      by_cases ha0 : a = 0
      · have hLHS : meanField K 1 β μ r ≠ 0 := by
          rw [hMF r, ha0]
          have hfac : (0 : ℝ) - μ - 0 * r = -μ := by ring
          rw [hfac]
          exact mul_ne_zero hr0.ne' (neg_ne_zero.mpr hμne)
        rw [ha0]
        exact iff_of_false hLHS (fun h => (not_lt_of_ge hμpos.le) h.1)
      · rw [hchar ha0 r]
        constructor
        · intro h
          rcases h with h0 | h1
          · exact (hr0.ne' h0).elim
          · have hapos : 0 < a := lt_of_le_of_ne ha0nonneg (Ne.symm ha0)
            have hlt : μ / a < 1 := by linarith [hr0, h1]
            exact ⟨(div_lt_one hapos).mp hlt, h1⟩
        · intro h
          exact Or.inr h.2
    · have hfun : meanField K 1 β μ = fun r => r * (a - μ - a * r) := funext hMF
      rw [hfun]
      have hA := hasDerivAt_id (0 : ℝ)
      have hB := (hasDerivAt_const (0 : ℝ) (a - μ)).sub ((hasDerivAt_id (0 : ℝ)).const_mul a)
      have hAB := hA.mul hB
      refine hAB.congr_deriv ?_
      change (1 : ℝ) * ((a - μ) - a * 0) + 0 * (0 - a * 1) = a - μ
      ring
    · rw [sub_pos, one_lt_div hμpos]
    · rw [sub_eq_zero, div_eq_one_iff_eq hμne]
    · have hdiv : Filter.Tendsto (fun b : ℝ => μ / b) (𝓝[>] μ) (𝓝 (μ / μ)) :=
        tendsto_const_nhds.div (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds) hμne
      rw [div_self hμne] at hdiv
      have hfin := Filter.Tendsto.const_sub 1 hdiv
      have h11 : (1 : ℝ) - 1 = 0 := sub_self 1
      rw [h11] at hfin
      exact hfin

end WantedExt.Biology.SimplicialContagionWanted
