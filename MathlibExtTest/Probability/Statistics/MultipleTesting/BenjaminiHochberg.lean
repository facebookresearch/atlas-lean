/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.MultipleTesting

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.BenjaminiHochberg

/-- Three p-values `0.01, 0.02, 0.5`. -/
noncomputable def p3 : Fin 3 → ℝ := ![1 / 100, 2 / 100, 1 / 2]

/-- At `q = 0.1` the BH thresholds are `q k / 3 = 1/30, 1/15, 1/10`; two p-values are below
`1/15` but only two (not three) are below `1/10`, so the step-up index is `2`. -/
theorem bhIndex_p3 : bhIndex (1 / 10) p3 = 2 := by
  have h2 : numBelow p3 (1 / 10 * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by
    rw [numBelow, show (Finset.univ.filter fun i =>
      p3 i ≤ 1 / 10 * ((2 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = {0, 1} by
        ext i; fin_cases i <;> norm_num [p3]]
    rfl
  have h3 : numBelow p3 (1 / 10 * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = 2 := by
    rw [numBelow, show (Finset.univ.filter fun i =>
      p3 i ≤ 1 / 10 * ((3 : ℕ) : ℝ) / ((3 : ℕ) : ℝ)) = {0, 1} by
        ext i; fin_cases i <;> norm_num [p3]]
    rfl
  have hge : 2 ≤ bhIndex (1 / 10) p3 := le_bhIndex (by norm_num) (by rw [h2])
  have hne : bhIndex (1 / 10) p3 ≠ 3 := by
    intro h
    have := bhIndex_le_numBelow (1 / 10) p3
    rw [h, h3] at this
    omega
  have hle := bhIndex_le (1 / 10) p3
  omega

/-- BH at `q = 0.1` rejects the two smallest p-values. -/
example : bhRejections (1 / 10) p3 = {0, 1} := by
  rw [bhRejections, bhIndex_p3]
  ext i
  fin_cases i <;> norm_num [p3]

example : (bhRejections (1 / 10) p3).card = 2 := by
  rw [card_bhRejections (by norm_num), bhIndex_p3]

/-- The p-values that BH rejects at `q = 0.1` are at most `0.1`. -/
example : ∀ i ∈ bhRejections (1 / 10) p3, p3 i ≤ 1 / 10 :=
  fun _ hi => le_of_mem_bhRejections (by norm_num) hi

/-- The hypothesis `q ≥ 0` of `le_of_mem_bhRejections` is needed: at `q = -1` a single p-value
`0` is not below the threshold `-1` at `k = 1`, so the step-up index is `0`, whose threshold `0`
rejects it although `0 > q`. -/
example : (0 : Fin 1) ∈ bhRejections (-1) (fun _ => 0) ∧ ¬ (0 : ℝ) ≤ -1 := by
  have h1 : numBelow (fun _ : Fin 1 => (0 : ℝ)) (-1 * ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ)) = 0 := by
    rw [numBelow, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    norm_num
  have h0 : bhIndex (-1) (fun _ : Fin 1 => (0 : ℝ)) = 0 := by
    have hne : bhIndex (-1) (fun _ : Fin 1 => (0 : ℝ)) ≠ 1 := by
      intro h
      have := bhIndex_le_numBelow (-1) (fun _ : Fin 1 => (0 : ℝ))
      rw [h, h1] at this
      omega
    have hle := bhIndex_le (-1) (fun _ : Fin 1 => (0 : ℝ))
    omega
  refine ⟨?_, by norm_num⟩
  simp only [bhRejections, Finset.mem_filter, Finset.mem_univ, true_and, h0]
  norm_num

/-- Leave-one-out, rejected case: replacing the rejected p-value `p3 0` by `0` keeps the
index `2`. -/
example : bhIndex (1 / 10) (Function.update p3 0 0) = 2 := by
  have h0 : (0 : Fin 3) ∈ bhRejections (1 / 10) p3 := by
    rw [bhRejections, bhIndex_p3]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    norm_num [p3]
  rw [← (mem_bhRejections_iff_bhIndex_eq_update (by norm_num) p3 0).1 h0, bhIndex_p3]

/-- Leave-one-out, non-rejected case: replacing the non-rejected p-value `p3 2` by `0` changes
the index, and `p3 2` exceeds the threshold computed from the modified p-values. -/
example : bhIndex (1 / 10) (Function.update p3 2 0) ≠ 2 ∧
    1 / 10 * (bhIndex (1 / 10) (Function.update p3 2 0) : ℝ) / ((3 : ℕ) : ℝ) < p3 2 := by
  have h2 : (2 : Fin 3) ∉ bhRejections (1 / 10) p3 := by
    rw [bhRejections, bhIndex_p3]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    norm_num [p3]
  refine ⟨fun h => h2 ?_, lt_of_not_ge fun h => h2 ?_⟩
  · rw [mem_bhRejections_iff_bhIndex_eq_update (by norm_num), h, bhIndex_p3]
  · exact (mem_bhRejections_iff_le_bhIndex_update (by norm_num) p3 2).2 h

/-- No sign condition: at any level `q ≥ 0` (including `q = 0`), a p-value `≤ 0` (negative, or
tied at `0`) is rejected, and replacing it by `0` leaves the BH index unchanged. -/
example {m : ℕ} {q : ℝ} (hq : 0 ≤ q) (p : Fin m → ℝ) (i : Fin m) (hi : p i ≤ 0) :
    i ∈ bhRejections q p ∧ bhIndex q p = bhIndex q (Function.update p i 0) := by
  have h : i ∈ bhRejections q p :=
    (mem_bhRejections_iff_le_bhIndex_update hq p i).2 (hi.trans (by positivity))
  exact ⟨h, (mem_bhRejections_iff_bhIndex_eq_update hq p i).1 h⟩

/-- The uniform law on `[0, 1]` is a probability measure. -/
instance : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- Non-vacuity: one uniform p-value with a true null satisfies every hypothesis of the BH
theorem, which then bounds the FDR by `q`. -/
example {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ ω, falseDiscoveryProportion Finset.univ (bhRejections q fun _ : Fin 1 => ω)
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ q * (Finset.univ : Finset (Fin 1)).card / 1 := by
  simpa using integral_falseDiscoveryProportion_bhRejections_le
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ : Fin 1 => id) (fun _ => measurable_id)
    (iIndepFun.of_subsingleton) Finset.univ (fun _ _ => HasLaw.id) q hq₀ hq₁

/-- A fair coin on `Bool`: the law of a discrete p-value taking the values `1 / 2` and `1`. -/
noncomputable def coin : Measure Bool :=
  (2 : ENNReal)⁻¹ • Measure.dirac true + (2 : ENNReal)⁻¹ • Measure.dirac false

/-- The fair coin is a probability measure. -/
instance : IsProbabilityMeasure coin :=
  ⟨by simp [coin, ENNReal.inv_two_add_inv_two]⟩

/-- The discrete p-value `1 / 2` (heads) or `1` (tails); it is not uniform. -/
noncomputable def coinP (b : Bool) : ℝ := if b then 1 / 2 else 1

/-- The coin p-value is valid: `P(coinP ≤ t)` is `0` for `t < 1 / 2`, `1 / 2` for
`1 / 2 ≤ t < 1`, and `1` at `t = 1`. -/
theorem isValidPValue_coinP : IsValidPValue coin coinP := by
  intro t ⟨ht₀, ht₁⟩
  rcases eq_or_lt_of_le ht₁ with rfl | hlt
  · simpa using prob_le_one
  · by_cases hhalf : 1 / 2 ≤ t
    · have hset : {b | coinP b ≤ t} = {true} := by
        ext b; cases b <;> simp [coinP] <;> linarith
      rw [hset]
      calc coin {true} = 2⁻¹ := by simp [coin]
        _ = ENNReal.ofReal (1 / 2) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hhalf
    · replace hhalf := not_le.mp hhalf
      have hset : {b | coinP b ≤ t} = ∅ := by
        ext b; cases b <;> simp [coinP] <;> linarith
      simp [hset]

/-- Non-vacuity of the super-uniform BH theorem with a genuinely discrete (non-uniform) true-null
p-value: the FDR is still at most `q`. -/
example {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ b, falseDiscoveryProportion Finset.univ (bhRejections q fun _ : Fin 1 => coinP b) ∂coin ≤
      q * (Finset.univ : Finset (Fin 1)).card / 1 := by
  simpa using integral_falseDiscoveryProportion_bhRejections_le_of_isValidPValue
    coin (fun _ : Fin 1 => coinP) (fun _ => measurable_from_top)
    (iIndepFun.of_subsingleton) Finset.univ (fun _ _ => isValidPValue_coinP) q hq₀ hq₁

/-- `H_3 = 1 + 1/2 + 1/3 = 11/6`, the harmonic factor in the BY level for `m = 3`. -/
example : (harmonic 3 : ℝ) = 11 / 6 := by
  norm_num [harmonic, Finset.sum_range_succ]

example : (1 : ℝ) ≤ harmonic 2 := one_le_harmonic (by norm_num)

/-- Non-vacuity of the Benjamini–Yekutieli theorem under perfect dependence: both p-values are the
same uniform random variable, so they are as far from independent as possible, and no independence
hypothesis is supplied. BH at level `q / H_2` still has FDR at most `q * 2 / 2`. -/
example {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ ω, falseDiscoveryProportion Finset.univ (bhRejections (q / harmonic 2) fun _ : Fin 2 => ω)
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ q * 2 / 2 := by
  simpa using integral_falseDiscoveryProportion_bhRejections_le_of_arbitrary_dependence
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ : Fin 2 => id) (fun _ => measurable_id)
    Finset.univ (fun _ _ => isValidPValue_of_hasLaw_uniform HasLaw.id) q hq₀ hq₁

/-! ### PRDS -/

/-- Boundary: with `m = 0` the PRDS theorem applies (PRDS on `∅` is automatic) and bounds the FDR
by `q * 0 / 0 = 0`. -/
example {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (p : Fin 0 → Bool → ℝ) :
    ∫ b, falseDiscoveryProportion ∅ (bhRejections q fun i => p i b) ∂coin ≤ 0 := by
  simpa using integral_falseDiscoveryProportion_bhRejections_le_of_isPRDSOn coin p
    (fun _ => measurable_from_top) ∅ (isPRDSOn_empty coin p) (by simp) q hq₀ hq₁

/-- Two independent fair coins, as the product measure on `Fin 2 → Bool`. -/
noncomputable def coin2 : Measure (Fin 2 → Bool) := Measure.pi fun _ => coin

/-- The product of two fair coins is a probability measure. -/
instance : IsProbabilityMeasure coin2 := by
  unfold coin2
  infer_instance

/-- The coordinate p-values of `coin2` are measurable. -/
theorem measurable_coin2 (j : Fin 2) : Measurable fun ω : Fin 2 → Bool => coinP (ω j) :=
  (show Measurable coinP from measurable_from_top).comp (measurable_pi_apply j)

/-- The two coordinates of `coin2` are independent. -/
theorem iIndepFun_coin2 : iIndepFun (fun (j : Fin 2) (ω : Fin 2 → Bool) => coinP (ω j)) coin2 :=
  iIndepFun_pi (X := fun _ => coinP) fun _ => measurable_from_top.aemeasurable

/-- Each coordinate p-value of `coin2` is valid: its law is the fair coin. -/
theorem isValidPValue_coin2 (j : Fin 2) : IsValidPValue coin2 fun ω => coinP (ω j) := by
  intro t ht
  calc coin2 {ω | coinP (ω j) ≤ t} = (coin2.map (Function.eval j)) {b | coinP b ≤ t} := by
        rw [Measure.map_apply (measurable_pi_apply j) (MeasurableSet.of_discrete)]; rfl
    _ = coin {b | coinP b ≤ t} := by
        have huniv : coin {false, true} = 1 := by
          rw [show ({false, true} : Set Bool) = Set.univ by ext b; cases b <;> simp]
          exact measure_univ
        simp [coin2, Measure.pi_map_eval, huniv]
    _ ≤ ENNReal.ofReal t := isValidPValue_coinP t ht

/-- Independent discrete p-values are PRDS on every `H0`, so the PRDS theorem gives FDR at most
`q * 2 / 2` for two independent coin p-values that are both true nulls. -/
example {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ ω, falseDiscoveryProportion Finset.univ (bhRejections q fun j : Fin 2 => coinP (ω j))
      ∂coin2 ≤ q * 2 / 2 := by
  simpa using integral_falseDiscoveryProportion_bhRejections_le_of_isPRDSOn coin2
    (fun j ω => coinP (ω j)) measurable_coin2 Finset.univ
    (isPRDSOn_of_iIndepFun coin2 _ measurable_coin2 iIndepFun_coin2 _)
    (fun j _ => isValidPValue_coin2 j) q hq₀ hq₁

/-- Perfect positive dependence is PRDS: two identical uniform p-values `p 0 = p 1 = U` are a
nondecreasing function of either coordinate. -/
theorem isPRDSOn_comonotone :
    IsPRDSOn (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ : Fin 2 => id) Finset.univ :=
  isPRDSOn_of_monotone_comp _ _ (fun _ => measurable_id) _ fun _ _ =>
    ⟨fun x _ => x, fun _ _ h _ => h, fun _ => rfl⟩

/-- Under perfect positive dependence the PRDS theorem runs BH at the full level `q` (compare the
Benjamini–Yekutieli fixture above, which needs the smaller level `q / H_2`). -/
example {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ ω, falseDiscoveryProportion Finset.univ (bhRejections q fun _ : Fin 2 => ω)
      ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) ≤ q * 2 / 2 := by
  simpa using integral_falseDiscoveryProportion_bhRejections_le_of_isPRDSOn
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (fun _ : Fin 2 => id) (fun _ => measurable_id)
    Finset.univ isPRDSOn_comonotone (fun _ _ => isValidPValue_of_hasLaw_uniform HasLaw.id)
    q hq₀ hq₁

/-- Antithetic coin p-values: `p 0 = coinP b` and `p 1 = coinP (!b)`; exactly one is `1 / 2`. -/
noncomputable def antiP : Fin 2 → Bool → ℝ := ![coinP, fun b => coinP (!b)]

/-- The flipped coin p-value is valid. -/
theorem isValidPValue_coinP_not : IsValidPValue coin fun b => coinP (!b) := by
  intro t ⟨ht₀, ht₁⟩
  rcases eq_or_lt_of_le ht₁ with rfl | hlt
  · simpa using prob_le_one
  · by_cases hhalf : 1 / 2 ≤ t
    · have hset : {b | coinP (!b) ≤ t} = {false} := by
        ext b; cases b <;> simp [coinP] <;> linarith
      rw [hset]
      calc coin {false} = 2⁻¹ := by simp [coin]
        _ = ENNReal.ofReal (1 / 2) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
        _ ≤ ENNReal.ofReal t := ENNReal.ofReal_le_ofReal hhalf
    · replace hhalf := not_le.mp hhalf
      have hset : {b | coinP (!b) ≤ t} = ∅ := by
        ext b; cases b <;> simp [coinP] <;> linarith
      simp [hset]

/-- The antithetic pair is **not** PRDS on `{0, 1}`: for the increasing set `D = {x | 1 ≤ x 1}`,
`P(D | p 0 ≤ 1/2) = 1` but `P(D | p 0 ≤ 1) = 1/2`, so the conditional tail decreases, contradicting
`IsPRDSOn.measure_inter_mul_le`. -/
theorem not_isPRDSOn_antiP : ¬ IsPRDSOn coin antiP Finset.univ := by
  intro h
  have hD : MeasurableSet {x : Fin 2 → ℝ | 1 ≤ x 1} :=
    measurableSet_le measurable_const (measurable_pi_apply 1)
  have hup : IsUpperSet {x : Fin 2 → ℝ | 1 ≤ x 1} := fun x y hxy hx => hx.trans (hxy 1)
  have key := h.measure_inter_mul_le (fun _ => measurable_from_top) (Finset.mem_univ 0) hD hup
    (show (1 / 2 : ℝ) ≤ 1 by norm_num)
  have h1 : {b | (fun j => antiP j b) ∈ {x : Fin 2 → ℝ | 1 ≤ x 1}} ∩
      {b | antiP 0 b ≤ 1 / 2} = {true} := by
    ext b; cases b <;> norm_num [antiP, coinP]
  have h2 : {b | antiP 0 b ≤ 1} = Set.univ := by
    ext b; cases b <;> norm_num [antiP, coinP]
  have h3 : {b | (fun j => antiP j b) ∈ {x : Fin 2 → ℝ | 1 ≤ x 1}} ∩
      {b | antiP 0 b ≤ 1} = {true} := by
    ext b; cases b <;> norm_num [antiP, coinP]
  have h4 : {b | antiP 0 b ≤ 1 / 2} = {true} := by
    ext b; cases b <;> norm_num [antiP, coinP]
  rw [h1, h3, h2, h4] at key
  have c1 : coin {true} = 2⁻¹ := by simp [coin]
  rw [c1, measure_univ, mul_one] at key
  have h12 : (1 : ENNReal) ≤ 2⁻¹ := by
    calc (1 : ENNReal) = 2 * 2⁻¹ := (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * (2⁻¹ * 2⁻¹) := by gcongr
      _ = 2⁻¹ := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  rw [ENNReal.one_le_inv] at h12
  norm_num at h12

/-- The Benjamini–Yekutieli arbitrary-dependence theorem does apply to the antithetic pair,
which is not PRDS (`not_isPRDSOn_antiP`). -/
example {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ∫ b, falseDiscoveryProportion Finset.univ (bhRejections (q / harmonic 2) fun j => antiP j b)
      ∂coin ≤ q * 2 / 2 := by
  simpa using integral_falseDiscoveryProportion_bhRejections_le_of_arbitrary_dependence coin
    antiP (fun _ => measurable_from_top) Finset.univ
    (fun j _ => by
      fin_cases j
      · exact isValidPValue_coinP
      · exact isValidPValue_coinP_not) q hq₀ hq₁

/-! ### Refuting PRDS -/

/-- The separation criterion re-derives `not_isPRDSOn_antiP` with `s = 1/2`, `t = 1`, `u = 1`:
`p 0 ≤ 1/2` only at `true`, where `p 1 = 1`; `1/2 < p 0 ≤ 1` only at `false`, where
`p 1 = 1/2 < 1`. -/
example : ¬ IsPRDSOn coin antiP Finset.univ := by
  have hA : {b | antiP 0 b ≤ 1 / 2} = {true} := by
    ext b; cases b <;> norm_num [antiP, coinP]
  have hB : {b | 1 / 2 < antiP 0 b ∧ antiP 0 b ≤ 1} = {false} := by
    ext b; cases b <;> norm_num [antiP, coinP]
  refine not_isPRDSOn_of_separated (i := 0) (k := 1) (s := 1 / 2) (t := 1) (u := 1)
    (fun _ => measurable_from_top) (Finset.mem_univ 0) ?_ ?_
    (ae_of_all _ fun b hb => ?_) (ae_of_all _ fun b h1 h2 => ?_)
  · rw [hA]; simp [coin]
  · rw [hB]; simp [coin]
  · revert hb; cases b <;> norm_num [antiP, coinP]
  · revert h1 h2; cases b <;> norm_num [antiP, coinP]

/-- Three outcomes of mass `1` each. -/
noncomputable def three : Measure (Fin 3) :=
  Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2

instance : IsFiniteMeasure three := by
  unfold three
  infer_instance

instance : NeZero three := ⟨by
  intro h
  have := congrArg (fun μ : Measure (Fin 3) => μ {0}) h
  simp [three] at this⟩

/-- `p 0 = (0, 1, 1)` and `p 1 = (1, 1, 0)` on the outcomes `0, 1, 2`. -/
noncomputable def slabP : Fin 2 → Fin 3 → ℝ := ![![0, 1, 1], ![1, 1, 0]]

/-- An almost-sure statement under `three` holds at every outcome. -/
theorem forall_of_ae_three {P : Fin 3 → Prop} (h : ∀ᵐ ω ∂three, P ω) (ω : Fin 3) : P ω := by
  simp only [three, ae_add_measure_iff, ae_dirac_eq, Filter.eventually_pure] at h
  fin_cases ω
  · exact h.1.1
  · exact h.1.2
  · exact h.2

/-- The reversed-conditional-probability criterion is strictly more general than separation: for
`D = {x | 1 ≤ x 1}`, `s = 0`, `t = 1`, `P(D | p 0 ≤ 0) = 1 > 1/2 = P(D | 0 < p 0 ≤ 1)`, so
`slabP` is not PRDS on `{0}`, although (next example) no threshold `u` separates for `s = 0`,
`t = 1`. -/
example : ¬ IsPRDSOn three slabP {0} := by
  have hA : {ω | slabP 0 ω ≤ 0} = {0} := by
    ext ω; fin_cases ω <;> norm_num [slabP]
  have hB : {ω | 0 < slabP 0 ω ∧ slabP 0 ω ≤ 1} = {1, 2} := by
    ext ω; fin_cases ω <;> norm_num [slabP]
  have hDA : {ω | (fun j => slabP j ω) ∈ {x : Fin 2 → ℝ | 1 ≤ x 1}} ∩ {ω | slabP 0 ω ≤ 0} =
      {0} := by
    ext ω; fin_cases ω <;> norm_num [slabP]
  have hDB : {ω | (fun j => slabP j ω) ∈ {x : Fin 2 → ℝ | 1 ≤ x 1}} ∩
      {ω | 0 < slabP 0 ω ∧ slabP 0 ω ≤ 1} = {1} := by
    ext ω; fin_cases ω <;> norm_num [slabP]
  refine not_isPRDSOn_of_measure_inter_mul_lt (fun _ => measurable_from_top)
    (Finset.mem_singleton_self 0) (D := {x : Fin 2 → ℝ | 1 ≤ x 1})
    (measurableSet_le measurable_const (measurable_pi_apply 1))
    (fun x y hxy hx => hx.trans (hxy 1)) (s := 0) (t := 1) ?_
  rw [hDA, hDB, hA, hB]
  simp [three]
  norm_num

/-- For `slabP`, `i = 0`, `k = 1`, `s = 0`, `t = 1`, no `u` satisfies the hypotheses of
`not_isPRDSOn_of_separated`: outcome `0` forces `u ≤ 1`, outcome `1` forces `1 < u`. -/
example (u : ℝ) : ¬ ((∀ᵐ ω ∂three, slabP 0 ω ≤ 0 → u ≤ slabP 1 ω) ∧
    ∀ᵐ ω ∂three, 0 < slabP 0 ω → slabP 0 ω ≤ 1 → slabP 1 ω < u) := by
  rintro ⟨hA, hB⟩
  have h0 := forall_of_ae_three hA 0
  have h1 := forall_of_ae_three hB 1
  norm_num [slabP] at h0 h1
  linarith

/-- The comonotone coin pair `p 0 = p 1 = coinP` is PRDS. -/
theorem isPRDSOn_coin_comonotone : IsPRDSOn coin (fun _ : Fin 2 => coinP) Finset.univ :=
  isPRDSOn_of_monotone_comp _ _ (fun _ => measurable_from_top) _ fun _ _ =>
    ⟨fun x _ => x, fun _ _ h _ => h, fun _ => rfl⟩

/-- Boundary: the slab inequality of `IsPRDSOn.measure_inter_mul_measure_slab_le` holds with
equality. Here `D = {x | 1/2 ≤ x 1}` contains the whole support, so both sides are
`μ (p 0 ≤ s) * μ (s < p 0 ≤ t)` for any family and comonotonicity plays no part; with `s = 1/2`,
`t = 1` they are `coin {true} * coin {false} = 1/4`. -/
example : coin ({b | (fun _ : Fin 2 => coinP b) ∈ {x : Fin 2 → ℝ | 1 / 2 ≤ x 1}} ∩
      {b | coinP b ≤ 1 / 2}) * coin {b | 1 / 2 < coinP b ∧ coinP b ≤ 1} =
    coin ({b | (fun _ : Fin 2 => coinP b) ∈ {x : Fin 2 → ℝ | 1 / 2 ≤ x 1}} ∩
      {b | 1 / 2 < coinP b ∧ coinP b ≤ 1}) * coin {b | coinP b ≤ 1 / 2} ∧
    coin ({b | (fun _ : Fin 2 => coinP b) ∈ {x : Fin 2 → ℝ | 1 / 2 ≤ x 1}} ∩
      {b | coinP b ≤ 1 / 2}) * coin {b | 1 / 2 < coinP b ∧ coinP b ≤ 1} = 4⁻¹ := by
  have hle := isPRDSOn_coin_comonotone.measure_inter_mul_measure_slab_le
    (fun _ => measurable_from_top) (Finset.mem_univ 0) (D := {x : Fin 2 → ℝ | 1 / 2 ≤ x 1})
    (measurableSet_le measurable_const (measurable_pi_apply 1))
    (fun x y hxy hx => le_trans hx (hxy 1)) (1 / 2) 1
  have h1 : {b | (fun _ : Fin 2 => coinP b) ∈ {x : Fin 2 → ℝ | 1 / 2 ≤ x 1}} ∩
      {b | coinP b ≤ 1 / 2} = {true} := by
    ext b; cases b <;> norm_num [coinP]
  have h2 : {b | (fun _ : Fin 2 => coinP b) ∈ {x : Fin 2 → ℝ | 1 / 2 ≤ x 1}} ∩
      {b | 1 / 2 < coinP b ∧ coinP b ≤ 1} = {false} := by
    ext b; cases b <;> norm_num [coinP]
  have h3 : {b | 1 / 2 < coinP b ∧ coinP b ≤ 1} = {false} := by
    ext b; cases b <;> norm_num [coinP]
  have h4 : {b | coinP b ≤ 1 / 2} = {true} := by
    ext b; cases b <;> norm_num [coinP]
  have ht : coin {true} = 2⁻¹ := by simp [coin]
  have hf : coin {false} = 2⁻¹ := by simp [coin]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · rw [h1, h2, h3, h4]
    exact (mul_comm _ _).le
  rw [h1, h3, ht, hf]
  rw [← ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
  norm_num

/-- `bhIndex` is the generic step-up index of `MultipleTesting.Basic` with thresholds
`q k / m`, so `bhIndex_p3` evaluates `stepUpIndex` too. -/
example : stepUpIndex (fun k => 1 / 10 * (k : ℝ) / ((3 : ℕ) : ℝ)) p3 = 2 := bhIndex_p3

/-- `bhIndex_eq_sup` on the example: the finite-supremum form also gives `2`. -/
example : (Finset.range (3 + 1)).sup
    (fun k => if k ≤ numBelow p3 (1 / 10 * (k : ℝ) / ((3 : ℕ) : ℝ)) then k else 0) = 2 :=
  (bhIndex_eq_sup (1 / 10) p3).symm.trans bhIndex_p3

/-- `measurable_bhIndex` for the coordinate projections. -/
example (q : ℝ) : Measurable fun x : Fin 3 → ℝ => bhIndex q x :=
  measurable_bhIndex (fun i (x : Fin 3 → ℝ) => x i) (fun i => measurable_pi_apply i) q

/-! PRDS is stated for a nonzero measure: under the zero measure, for which every p-value
vector would be PRDS, it does not elaborate. -/

/--
error: failed to synthesize instance of type class
  NeZero 0

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Prop := IsPRDSOn (0 : Measure (Fin 3)) slabP {0}

/-- For a p-value that is not almost everywhere measurable, `μ.map (p i)` is Mathlib's fallback
Dirac mass and the PRDS condition holds with a constant `g`, as the docstring of `IsPRDSOn`
states; the theorems therefore assume measurable p-values. -/
example {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [NeZero μ]
    (p : Fin 1 → Ω → ℝ) (hp : ¬ AEMeasurable (p 0) μ) : IsPRDSOn μ p {0} := by
  intro i hi D _ _
  have hi0 : i = 0 := by simpa using hi
  subst hi0
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hp (NeZero.ne μ)]
  refine ⟨fun _ => condDistrib (fun ω j => p j ω) (p 0) μ Classical.ofNonempty D,
    monotone_const, ?_⟩
  rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure]

end MathlibExtTest.Probability.Statistics.MultipleTesting.BenjaminiHochberg
