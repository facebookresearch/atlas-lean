/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PoissonDNdS

/-!
# Tests for the Poisson dN/dS model

Exact witnesses on a two-class model (`Fin 2`, reference class `0`): the parameters are
satisfiable, the neutral and the fixed-rate estimates are the closed forms, a parameter that
fits every total of a non-saturated count vector is the maximum likelihood estimate while a
perturbed one is not, the likelihood ratio statistic of the global test takes the exact value
`28 log (8 / 7)`, and incompatible data have probability `0`.
-/

@[expose] public section

open Domains.Biology.CancerGenomics.PoissonDNdS Finset Real

namespace DomainsTest.Biology.CancerGenomics.PoissonDNdS

private theorem sum_impact {M : Type*} [AddCommMonoid M] (f : Impact → M) :
    ∑ k, f k = f .synonymous + f .missense + f .nonsense + f .essentialSplice := by
  rw [show (univ : Finset Impact) =
    {.synonymous, .missense, .nonsense, .essentialSplice} from rfl]
  simp [add_assoc]

/-! ### Counting classes -/

example : Fintype.card TrinucleotideClass = 192 := card_trinucleotideClass

example : Fintype.card Impact = 4 := rfl

example : Fintype.card PyrimidineSubstitution = 6 := rfl

example : Fintype.card Strand = 2 := rfl

/-! ### A two-class example -/

/-- Sites per impact `(s, m, n, e)` of class `0`: `(6, 2, 4, 4)`; of class `1`: `(3, 1, 2, 2)`. -/
def sites : Fin 2 × Impact → ℕ := fun c =>
  match c.2 with
  | .synonymous => if c.1 = 0 then 6 else 3
  | .missense => if c.1 = 0 then 2 else 1
  | .nonsense => if c.1 = 0 then 4 else 2
  | .essentialSplice => if c.1 = 0 then 4 else 2

/-- Counts per impact `(s, m, n, e)` of class `0`: `(4, 1, 1, 1)`; of class `1`: `(2, 3, 1, 1)`.
They differ from the fitted means `(3, 2, 1, 1)` of `θhat` in both classes. -/
def counts : Fin 2 × Impact → ℕ := fun c =>
  match c.2 with
  | .synonymous => if c.1 = 0 then 4 else 2
  | .missense => if c.1 = 0 then 1 else 3
  | .nonsense => 1
  | .essentialSplice => 1

/-- The relative rates `r = (1, 2)`. -/
def rates : Fin 2 → ℝ := ![1, 2]

/-- A parameter with `t = 1/2`, `r = (1, 2)` and `ω = (1, 2, 1/2, 1/2)`: the non-vacuity
witness of `Params`. -/
noncomputable def θhat : Params (Fin 2) 0 where
  t := 1 / 2
  r := rates
  ω k := match k with
    | .synonymous => 1
    | .missense => 2
    | .nonsense => 1 / 2
    | .essentialSplice => 1 / 2
  t_pos := by norm_num
  r_pos i := by fin_cases i <;> norm_num [rates]
  r_ref := rfl
  ω_pos k := by cases k <;> norm_num
  ω_syn := rfl

/-- The same rates and density with `ω_m = 3`: a perturbed parameter. -/
noncomputable def θbad : Params (Fin 2) 0 where
  t := 1 / 2
  r := rates
  ω k := match k with
    | .synonymous => 1
    | .missense => 3
    | .nonsense => 1 / 2
    | .essentialSplice => 1 / 2
  t_pos := by norm_num
  r_pos i := by fin_cases i <;> norm_num [rates]
  r_ref := rfl
  ω_pos k := by cases k <;> norm_num
  ω_syn := rfl

/-- The neutral estimate `t̂ = N_0 / Λ_0 = 7 / 16`, `r̂ = (1, (7 / 8) / (7 / 16)) = (1, 2)`. -/
noncomputable def θnull : Params (Fin 2) 0 where
  t := 7 / 16
  r := rates
  ω _ := 1
  t_pos := by norm_num
  r_pos i := by fin_cases i <;> norm_num [rates]
  r_ref := rfl
  ω_pos _ := one_pos
  ω_syn := rfl

theorem compatible : Compatible sites counts := fun c h => by
  rcases c with ⟨i, k⟩
  fin_cases i <;> cases k <;> simp [sites] at h

theorem mean_θhat (c : Fin 2 × Impact) :
    mean sites θhat c = match c.2 with
      | .synonymous => 3
      | .missense => 2
      | .nonsense => 1
      | .essentialSplice => 1 := by
  rcases c with ⟨i, k⟩
  fin_cases i <;> cases k <;> norm_num [mean, sites, θhat, rates]

/-! ### Maximum likelihood with all ratios free -/

theorem isMaxOn_θhat : IsMaxOn (logLik sites counts) Set.univ θhat := by
  rw [isMaxOn_logLik_iff compatible]
  refine ⟨fun i => ?_, fun k hk => ?_⟩
  · simp only [sum_impact, mean_θhat]
    fin_cases i <;> norm_num [counts]
  · simp only [Fin.sum_univ_two, mean_θhat]
    cases k <;> first | exact absurd rfl hk | norm_num [counts]

theorem not_isMaxOn_θbad : ¬ IsMaxOn (logLik sites counts) Set.univ θbad := by
  rw [isMaxOn_logLik_iff compatible]
  rintro ⟨-, h⟩
  have := h .missense (by decide)
  norm_num [Fin.sum_univ_two, mean, sites, counts, θbad, rates] at this

-- `ω̂_m` is the observed number `4` of missense mutations over its neutral expectation `2`.
example : θhat.ω .missense = 4 / 2 := by
  have h := omega_eq_div_neutralExpected compatible isMaxOn_θhat
    (k := .missense) ⟨0, by simp [sites]⟩
  have hE : neutralExpected sites θhat .missense = 2 := by
    norm_num [neutralExpected, Fin.sum_univ_two, sites, θhat, rates]
  rw [h, hE]
  norm_num [Fin.sum_univ_two, counts]

-- The synonymous counts are matched exactly: `n_s = 6 = E_s`.
example : ∑ i, (counts (i, .synonymous) : ℝ) = neutralExpected sites θhat .synonymous := by
  rw [sum_count_eq_mul_neutralExpected compatible isMaxOn_θhat, θhat.ω_syn, one_mul]

-- At most one estimate: every maximizer is `θhat`.
example (θ : Params (Fin 2) 0) (h : IsMaxOn (logLik sites counts) Set.univ θ) : θ = θhat :=
  eq_of_isMaxOn_logLik (fun c => by rcases c with ⟨i, k⟩; fin_cases i <;> cases k <;> simp [sites])
    h isMaxOn_θhat

/-! ### Neutral and fixed-rate estimates -/

theorem θnull_mem : θnull ∈ (neutral : Set (Params (Fin 2) 0)) :=
  (mem_neutral_iff θnull).mpr fun _ => rfl

theorem isMaxOn_θnull : IsMaxOn (logLik sites counts) neutral θnull := by
  rw [isMaxOn_logLik_neutral_iff compatible θnull_mem]
  intro i
  simp only [sum_impact]
  fin_cases i <;> norm_num [sites, counts, θnull, rates]

-- The closed forms `t̂ = N_0 / Λ_0 = 7 / 16` and `r̂_1 = (N_1 / Λ_1) / (N_0 / Λ_0) = 2`.
example : θnull.t = 7 / 16 ∧ θnull.r 1 = (7 / 8) / (7 / 16) := by
  have hΛ : ∀ i, 0 < ∑ k, (sites (i, k) : ℝ) := fun i => by
    simp only [sum_impact]
    fin_cases i <;> norm_num [sites]
  obtain ⟨ht, hr⟩ := neutral_mle compatible hΛ θnull_mem isMaxOn_θnull
  refine ⟨?_, ?_⟩
  · rw [ht]
    simp only [sum_impact]
    norm_num [sites, counts]
  · rw [hr 1]
    simp only [sum_impact]
    norm_num [sites, counts]

-- A neutral estimate exists: every class has a mutation.
example : ∃ θ ∈ (neutral : Set (Params (Fin 2) 0)), IsMaxOn (logLik sites counts) neutral θ :=
  ⟨θnull, θnull_mem, isMaxOn_θnull⟩

-- With the rates `r = (1, 2)` held fixed, `t̂ = n_s / E_s(r) = 6 / 12` and
-- `ω̂_m = (n_m / E_m(r)) / (n_s / E_s(r)) = (4 / 4) / (6 / 12) = 2`.
example : θhat.t = 6 / 12 ∧ θhat.ω .missense = (4 / 4) / (6 / 12) := by
  have hθ : θhat ∈ withRates rates := rfl
  have hmax : IsMaxOn (logLik sites counts) (withRates rates) θhat :=
    isMaxOn_θhat.of_subset (Set.subset_univ _)
  have hs : 0 < ∑ i, rates i * sites (i, .synonymous) := by
    norm_num [Fin.sum_univ_two, rates, sites]
  obtain ⟨ht, hω⟩ := withRates_mle compatible hθ hmax hs
  have hm : 0 < ∑ i, rates i * sites (i, .missense) := by
    norm_num [Fin.sum_univ_two, rates, sites]
  refine ⟨?_, ?_⟩
  · rw [ht]
    norm_num [Fin.sum_univ_two, rates, sites, counts]
  · rw [hω _ hm]
    norm_num [Fin.sum_univ_two, rates, sites, counts]

/-! ### Hypotheses and the likelihood ratio statistic -/

example : θhat ∈ (truncating : Set (Params (Fin 2) 0)) :=
  (mem_truncating_iff θhat).mpr rfl

example : θhat ∉ (neutral : Set (Params (Fin 2) 0)) := fun h => by
  have := (mem_neutral_iff θhat).mp h .missense
  norm_num [θhat] at this

example : 0 ≤ lrtStatistic sites counts neutral (truncating : Set (Params (Fin 2) 0)) :=
  lrtStatistic_nonneg compatible ⟨θnull, θnull_mem⟩ neutral_subset_truncating

-- The global test with all ratios free: `Λ = 2 ∑_c n c log (μ̂₁ c / μ̂₀ c) = 28 log (8 / 7)`.
example : lrtStatistic sites counts (hypothesis (i₀ := (0 : Fin 2)) fun _ : Impact => ())
    (hypothesis id) = 28 * log (8 / 7) := by
  rw [lrtStatistic_eq_sum (θ₁ := θhat) compatible θnull_mem
    (by rw [hypothesis_id]; exact Set.mem_univ θhat) isMaxOn_θnull
    (by rw [hypothesis_id]; exact isMaxOn_θhat)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, sum_impact, mean_θhat]
  norm_num [mean, sites, counts, θnull, rates]
  have e1 : log (21 / 8 : ℝ) = log 3 + log 7 - log 8 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (21 : ℝ) = 3 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have e2 : log (7 / 8 : ℝ) = log 7 - log 8 := Real.log_div (by norm_num) (by norm_num)
  have e3 : log (7 / 4 : ℝ) = log 7 - log 4 := Real.log_div (by norm_num) (by norm_num)
  have e4 : log (8 / 7 : ℝ) = log 8 - log 7 := Real.log_div (by norm_num) (by norm_num)
  have e6 : log (8 : ℝ) = log 2 + log 4 := by
    rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have e7 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [e1, e2, e3, e4]
  linarith [e6, e7]

/-! ### Compatibility -/

/-- Sites with no essential splice site in class `0`. -/
def sitesNoSplice : Fin 2 × Impact → ℕ := fun c =>
  if c = (0, .essentialSplice) then 0 else sites c

-- A mutation at a cell without sites has probability `0` under every parameter.
example (θ : Params (Fin 2) 0) : ¬ 0 < (countLaw sitesNoSplice θ).real {counts} := by
  rw [countLaw_real_singleton_pos_iff]
  intro h
  have := h (0, .essentialSplice) (by simp [sitesNoSplice])
  simp [counts] at this

end DomainsTest.Biology.CancerGenomics.PoissonDNdS
