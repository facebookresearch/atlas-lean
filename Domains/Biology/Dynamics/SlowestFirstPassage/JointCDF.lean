/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.SlowestFirstPassage.OrderStatistic
public import Domains.Biology.Dynamics.SlowestFirstPassage.PoissonCount
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Joint distribution functions of the slowest first-passage times

For independent, identically distributed observations and thresholds whose survival
probabilities are asymptotically `e m / N`, the joint distribution function of the `k + 1`
slowest of `N` observations tends to the probability that independent Poisson counts with the
increments of the running maximum of `e` as means have bounded partial sums.
-/

@[expose] public section

namespace WantedExt.Biology.SlowestFirstPassageWanted

open MeasureTheory ProbabilityTheory Filter Topology Finset

/-- Counting maps on `Fin (N + 1)` by their value at `0` and their tail. -/
private lemma card_filter_fin_succ {β : Type*} [Fintype β] {N : ℕ}
    (p : (Fin (N + 1) → β) → Prop) [DecidablePred p] :
    #{σ | p σ} = ∑ b, #{τ : Fin N → β | p (Fin.cons b τ)} := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type' (f := fun (b : β) (τ : Fin N → β) =>
    (if p (Fin.cons b τ) then 1 else 0 : ℕ))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => β)
    (fun q => (if p (Fin.cons q.1 q.2) then 1 else 0 : ℕ)) (fun σ => if p σ then 1 else 0)
    (fun _ => rfl)).symm

private lemma descFactorial_succ_eq (N s : ℕ) :
    (N + 1).descFactorial s = N.descFactorial s + s * N.descFactorial (s - 1) := by
  rcases s with _ | s
  · simp
  · rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel]
    rcases le_or_gt s N with h | h
    · have : N - s + (s + 1) = N + 1 := by omega
      rw [← this, add_mul]
    · simp [Nat.descFactorial_of_lt h]

/-- The number of maps `Fin N → Option α` taking each value `some a` exactly `n a` times,
times `∏ a, (n a)!`, is the falling factorial `N (N - 1) ⋯ (N - ∑ a, n a + 1)`. -/
private lemma card_count_mul_prod_factorial {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (N : ℕ) (n : α → ℕ),
    #{σ : Fin N → Option α | ∀ a, #{i | σ i = some a} = n a} * ∏ a, (n a).factorial =
      N.descFactorial (∑ a, n a)
  | 0, n => by
    by_cases h : ∀ a, n a = 0
    · have : n = 0 := funext h
      subst this
      simp
    · push Not at h
      obtain ⟨a, ha⟩ := h
      have hs : 0 < ∑ a, n a :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero ha) (single_le_sum (by simp) (mem_univ a))
      rw [Nat.descFactorial_of_lt hs]
      have : #{σ : Fin 0 → Option α | ∀ a, #{i | σ i = some a} = n a} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro σ _ hσ
        exact ha ((hσ a).symm.trans (by simp))
      rw [this, zero_mul]
  | N + 1, n => by
    rw [card_filter_fin_succ, Fintype.sum_option]
    simp only [Fin.card_filter_univ_succ', Fin.cons_zero, Fin.cons_succ, reduceCtorEq,
      ite_false, zero_add, Option.some.injEq]
    rw [add_mul, card_count_mul_prod_factorial N n, sum_mul]
    have hterm : ∀ a₀, #{τ : Fin N → Option α |
        ∀ a, (if a₀ = a then 1 else 0) + #{i | τ i = some a} = n a} * ∏ a, (n a).factorial =
        n a₀ * N.descFactorial (∑ a, n a - 1) := by
      intro a₀
      by_cases h0 : n a₀ = 0
      · rw [h0, zero_mul]
        have : #{τ : Fin N → Option α |
            ∀ a, (if a₀ = a then 1 else 0) + #{i | τ i = some a} = n a} = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]
          intro τ _ hτ
          have := hτ a₀
          simp [h0] at this
        rw [this, zero_mul]
      · set n' := Function.update n a₀ (n a₀ - 1) with hn'
        have hfilt : (univ.filter fun τ : Fin N → Option α =>
            ∀ a, (if a₀ = a then 1 else 0) + #{i | τ i = some a} = n a) =
            univ.filter fun τ : Fin N → Option α => ∀ a, #{i | τ i = some a} = n' a := by
          refine filter_congr fun τ _ => forall_congr' fun a => ?_
          by_cases ha : a₀ = a
          · subst ha
            simp only [ite_true, hn', Function.update_self]
            omega
          · simp only [ha, ite_false, zero_add, hn', Function.update_of_ne (Ne.symm ha)]
        have hprod : ∏ a, (n a).factorial = n a₀ * ∏ a, (n' a).factorial := by
          rw [Fintype.prod_eq_mul_prod_compl a₀, Fintype.prod_eq_mul_prod_compl a₀]
          rw [hn', Function.update_self, ← mul_assoc, Nat.mul_factorial_pred h0]
          congr 1
          refine prod_congr rfl fun a ha => ?_
          rw [Function.update_of_ne (by simpa using ha)]
        have hsum : ∑ a, n' a = ∑ a, n a - 1 := by
          rw [Fintype.sum_eq_add_sum_compl a₀, Fintype.sum_eq_add_sum_compl a₀ n]
          rw [hn', Function.update_self]
          have : ∑ i ∈ {a₀}ᶜ, Function.update n a₀ (n a₀ - 1) i = ∑ i ∈ {a₀}ᶜ, n i :=
            sum_congr rfl fun a ha => by rw [Function.update_of_ne (by simpa using ha)]
          rw [this]
          omega
        rw [hfilt, hprod, mul_left_comm, card_count_mul_prod_factorial N n', hsum]
    rw [sum_congr rfl fun a₀ _ => hterm a₀, ← sum_mul, descFactorial_succ_eq]

private lemma prod_eq_pow_mul {α : Type*} [Fintype α] [DecidableEq α] {N : ℕ}
    (r : Option α → ℝ) (σ : Fin N → Option α) :
    ∏ i, r (σ i) = r none ^ (N - ∑ a, #{i | σ i = some a}) *
      ∏ a, r (some a) ^ #{i | σ i = some a} := by
  have hfib : ∏ i, r (σ i) = ∏ b, r b ^ #{i | σ i = b} := by
    rw [← prod_fiberwise univ σ]
    refine prod_congr rfl fun b _ => ?_
    rw [prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], prod_const]
  have hcard : #{i | σ i = none} + ∑ a, #{i | σ i = some a} = N := by
    have := card_eq_sum_card_fiberwise (f := σ) (s := univ) (t := univ)
      (fun _ _ => mem_coe.2 (mem_univ _))
    rw [card_univ, Fintype.card_fin, Fintype.sum_option] at this
    exact this.symm
  rw [hfib, Fintype.prod_option]
  congr 2
  omega

/-- Grouping the assignments of `N` observations to cells by their cell counts. -/
private lemma sum_good_eq {k N : ℕ} (r : Option (Fin (k + 1)) → ℝ) :
    ∑ σ ∈ univ.filter (fun σ : Fin N → Option (Fin (k + 1)) =>
        ∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), #{i | σ i = some m'} ≤ m),
      ∏ i, r (σ i) =
    ∑ n ∈ univ.filter (fun n : Fin (k + 1) → Fin (k + 1) =>
        ∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), (n m' : ℕ) ≤ m),
      (N.descFactorial (∑ j, (n j : ℕ)) : ℝ) / (∏ j, ((n j : ℕ).factorial : ℝ)) *
        (r none ^ (N - ∑ j, (n j : ℕ)) * ∏ j, r (some j) ^ (n j : ℕ)) := by
  set g : (Fin N → Option (Fin (k + 1))) → (Fin (k + 1) → Fin (k + 1)) :=
    fun σ j => ⟨min #{i | σ i = some j} k, by omega⟩ with hg
  have hle : ∀ σ : Fin N → Option (Fin (k + 1)),
      (∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), #{i | σ i = some m'} ≤ m) →
      ∀ j, #{i | σ i = some j} ≤ k := by
    intro σ hσ j
    calc #{i | σ i = some j} ≤ ∑ m' ∈ univ.filter (· ≤ j), #{i | σ i = some m'} :=
          single_le_sum (f := fun m' => #{i | σ i = some m'}) (fun _ _ => Nat.zero_le _)
            (by simp)
      _ ≤ j := hσ j
      _ ≤ k := Nat.lt_succ_iff.mp j.isLt
  have hgval : ∀ σ : Fin N → Option (Fin (k + 1)),
      (∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), #{i | σ i = some m'} ≤ m) →
      ∀ j, (g σ j : ℕ) = #{i | σ i = some j} := fun σ hσ j => by
    simp [hg, hle σ hσ j]
  rw [← sum_fiberwise_of_maps_to (g := g) (t := univ.filter (fun n : Fin (k + 1) → Fin (k + 1) =>
        ∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), (n m' : ℕ) ≤ m))]
  · refine sum_congr rfl fun n hn => ?_
    rw [mem_filter] at hn
    have hfilt : ((univ.filter (fun σ : Fin N → Option (Fin (k + 1)) =>
        ∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), #{i | σ i = some m'} ≤ m)).filter
          fun σ => g σ = n) =
        univ.filter fun σ : Fin N → Option (Fin (k + 1)) =>
          ∀ a, #{i | σ i = some a} = (n a : ℕ) := by
      ext σ
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hσ, rfl⟩ a
        exact (hgval σ hσ a).symm
      · intro hσ
        have hgood : ∀ m : Fin (k + 1),
            ∑ m' ∈ univ.filter (· ≤ m), #{i | σ i = some m'} ≤ m := by
          intro m
          simp only [hσ]
          exact hn.2 m
        refine ⟨hgood, funext fun a => Fin.ext ?_⟩
        rw [hgval σ hgood a, hσ a]
    rw [hfilt]
    have hcnt := card_count_mul_prod_factorial N (fun a => (n a : ℕ))
    have hcard : (#{σ : Fin N → Option (Fin (k + 1)) | ∀ a, #{i | σ i = some a} = (n a : ℕ)} : ℝ)
        = (N.descFactorial (∑ j, (n j : ℕ)) : ℝ) / ∏ j, ((n j : ℕ).factorial : ℝ) := by
      rw [eq_div_iff (prod_ne_zero_iff.2 fun j _ => by positivity)]
      rw [← Nat.cast_prod, ← Nat.cast_mul]
      convert congrArg (Nat.cast (R := ℝ)) hcnt using 4
      ext σ
      simp only [mem_filter]
    rw [← hcard, sum_congr rfl fun σ hσ => prod_eq_pow_mul r σ]
    have : ∀ σ ∈ univ.filter (fun σ : Fin N → Option (Fin (k + 1)) =>
          ∀ a, #{i | σ i = some a} = (n a : ℕ)),
        r none ^ (N - ∑ a, #{i | σ i = some a}) * ∏ a, r (some a) ^ #{i | σ i = some a} =
        r none ^ (N - ∑ j, (n j : ℕ)) * ∏ j, r (some j) ^ (n j : ℕ) := by
      intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ
      simp only [hσ]
    rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
  · intro σ hσ
    rw [mem_filter] at hσ ⊢
    refine ⟨mem_univ _, fun m => ?_⟩
    simp only [hgval σ hσ.2]
    exact hσ.2 m

private lemma tendsto_descFactorial_div_pow (s : ℕ) :
    Tendsto (fun N : ℕ => (N.descFactorial s : ℝ) / (N : ℝ) ^ s) atTop (𝓝 1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 : Tendsto (fun N : ℕ => 1 - (s : ℝ) / N) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (s : ℝ))
    have h2 := ih.mul h1
    rw [mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop (s + 1)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr (by omega)
      positivity
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
    field_simp

/-- Each multinomial term tends to the corresponding product of Poisson probabilities. -/
private lemma tendsto_term {k : ℕ} (r : ℕ → Option (Fin (k + 1)) → ℝ) (μ : Fin (k + 1) → ℝ)
    (hsum : ∀ N, r N none = 1 - ∑ j, r N (some j))
    (hr : ∀ j, Tendsto (fun N : ℕ => (N : ℝ) * r N (some j)) atTop (𝓝 (μ j)))
    (n : Fin (k + 1) → ℕ) :
    Tendsto (fun N : ℕ => (N.descFactorial (∑ j, n j) : ℝ) / (∏ j, ((n j).factorial : ℝ)) *
        (r N none ^ (N - ∑ j, n j) * ∏ j, r N (some j) ^ n j)) atTop
      (𝓝 (∏ j, Real.exp (-μ j) * μ j ^ n j / ((n j).factorial : ℝ))) := by
  set s := ∑ j, n j with hs
  have hr0 : ∀ j, Tendsto (fun N : ℕ => r N (some j)) atTop (𝓝 0) := by
    intro j
    have := (hr j).mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    field_simp
  have hnone : Tendsto (fun N => r N none) atTop (𝓝 1) := by
    simp_rw [hsum]
    simpa using tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ => hr0 j)
  have hexp : Tendsto (fun N : ℕ => r N none ^ N) atTop (𝓝 (Real.exp (-∑ j, μ j))) := by
    have : Tendsto (fun N : ℕ => (N : ℝ) * -(∑ j, r N (some j))) atTop (𝓝 (-∑ j, μ j)) := by
      simp_rw [mul_neg, mul_sum]
      exact (tendsto_finsetSum _ fun j _ => hr j).neg
    refine (Real.tendsto_one_add_pow_exp_of_tendsto this).congr fun N => ?_
    rw [hsum]
    ring
  have hpow : Tendsto (fun N => r N none ^ s) atTop (𝓝 1) := by simpa using hnone.pow s
  have hprod : Tendsto (fun N : ℕ => ∏ j, ((N : ℝ) * r N (some j)) ^ n j) atTop
      (𝓝 (∏ j, μ j ^ n j)) :=
    tendsto_finsetProd _ fun j _ => (hr j).pow _
  have hlim := (((tendsto_descFactorial_div_pow s).mul hprod).div_const
    (∏ j, ((n j).factorial : ℝ))).mul (hexp.div hpow one_ne_zero)
  have heq : ∏ j, Real.exp (-μ j) * μ j ^ n j / ((n j).factorial : ℝ) =
      1 * (∏ j, μ j ^ n j) / (∏ j, ((n j).factorial : ℝ)) * (Real.exp (-∑ j, μ j) / 1) := by
    rw [prod_div_distrib, prod_mul_distrib, ← sum_neg_distrib, Real.exp_sum]
    ring
  rw [heq]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop s, eventually_ne_atTop 0,
    hnone.eventually_ne (one_ne_zero : (1 : ℝ) ≠ 0)] with N hNs hN0 hrN
  have hN0' : (N : ℝ) ≠ 0 := by exact_mod_cast hN0
  simp only [Pi.div_apply]
  rw [pow_sub₀ _ hrN hNs]
  simp_rw [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [← hs]
  field_simp

/-- The running minimum of the thresholds: `tmin u m = min_{m' ≤ m} u m'`. -/
private noncomputable def tmin {k : ℕ} (u : Fin (k + 1) → ℝ) (m : Fin (k + 1)) : ℝ :=
  (univ.filter (· ≤ m)).inf' ⟨0, by simp⟩ u

private lemma tmin_antitone {k : ℕ} (u : Fin (k + 1) → ℝ) : Antitone (tmin u) := by
  intro m₁ m₂ h
  refine le_inf' _ _ fun b hb => inf'_le _ ?_
  simp only [mem_filter, mem_univ, true_and] at hb ⊢
  exact hb.trans h

/-- The cell of `x`: the least `m` with `v m < x`, or `none` if there is none. -/
private noncomputable def cell {k : ℕ} (v : Fin (k + 1) → ℝ) (x : ℝ) : Option (Fin (k + 1)) :=
  if h : ∃ m, v m < x then some (Fin.find _ h) else none

private lemma cell_eq_some_iff {k : ℕ} (v : Fin (k + 1) → ℝ) (x : ℝ) (j : Fin (k + 1)) :
    cell v x = some j ↔ v j < x ∧ ∀ j' < j, ¬ v j' < x := by
  unfold cell
  split_ifs with h
  · rw [Option.some.injEq, Fin.find_eq_iff]
  · simp only [false_iff, not_and]
    exact fun hj => absurd ⟨j, hj⟩ h

private lemma cell_eq_none_iff {k : ℕ} (v : Fin (k + 1) → ℝ) (x : ℝ) :
    cell v x = none ↔ ∀ m, ¬ v m < x := by
  unfold cell
  split_ifs with h
  · simp only [false_iff, not_forall, not_not]
    exact h
  · simpa using h

private lemma lt_iff_exists_cell {k : ℕ} {v : Fin (k + 1) → ℝ} (hv : Antitone v) (x : ℝ)
    (m : Fin (k + 1)) : v m < x ↔ ∃ j ≤ m, cell v x = some j := by
  constructor
  · intro hm
    have h : ∃ m, v m < x := ⟨m, hm⟩
    refine ⟨Fin.find _ h, Fin.find_le_of_pos h hm, ?_⟩
    simp [cell, h]
  · rintro ⟨j, hj, hc⟩
    exact (hv hj).trans_lt ((cell_eq_some_iff v x j).1 hc).1

private lemma measurableSet_cell {k : ℕ} (v : Fin (k + 1) → ℝ) (b : Option (Fin (k + 1))) :
    MeasurableSet (cell v ⁻¹' {b}) := by
  cases b with
  | none =>
    have : cell v ⁻¹' {none} = ⋂ m, Set.Iic (v m) := by
      ext x
      simp [cell_eq_none_iff]
    rw [this]
    exact MeasurableSet.iInter fun m => measurableSet_Iic
  | some j =>
    have : cell v ⁻¹' {some j} = Set.Ioi (v j) ∩ ⋂ j', ⋂ (_ : j' < j), Set.Iic (v j') := by
      ext x
      simp [cell_eq_some_iff]
    rw [this]
    exact measurableSet_Ioi.inter
      (MeasurableSet.iInter fun j' => MeasurableSet.iInter fun _ => measurableSet_Iic)

/-- The law of the cells of the first `N` observations, by independence and identical
distribution. -/
private lemma measure_cells_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hindep : iIndepFun τ P) (hident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    {β : Type*} [Fintype β] (c : ℝ → β) (hc : ∀ b, MeasurableSet (c ⁻¹' {b}))
    (N : ℕ) (G : (Fin N → β) → Prop) [DecidablePred G] :
    (P {ω | G (fun i => c (τ i ω))}).toReal =
      ∑ σ ∈ univ.filter G, ∏ i, (P (τ 0 ⁻¹' (c ⁻¹' {σ i}))).toReal := by
  set X : Ω → (Fin N → β) := fun ω i => c (τ i ω) with hX
  have hfib : ∀ σ : Fin N → β,
      X ⁻¹' {σ} = ⋂ i ∈ (univ : Finset (Fin N)), τ i ⁻¹' (c ⁻¹' {σ i}) := by
    intro σ
    ext ω
    simp [hX, funext_iff]
  have hmeas : ∀ σ : Fin N → β, MeasurableSet (X ⁻¹' {σ}) := by
    intro σ
    rw [hfib]
    exact Finset.measurableSet_biInter _ fun i _ => hτ i (hc _)
  have hset : {ω | G (X ω)} = X ⁻¹' ↑(univ.filter G) := by
    ext ω
    simp
  rw [hset, ← sum_measure_preimage_singleton _ fun σ _ => hmeas σ,
    ENNReal.toReal_sum fun σ _ => measure_ne_top _ _]
  refine sum_congr rfl fun σ _ => ?_
  rw [hfib, (hindep.precomp Fin.val_injective).measure_inter_preimage_eq_mul univ
    (sets := fun i => c ⁻¹' {σ i}) fun i _ => hc _, ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [(hident i).measure_mem_eq (hc _)]

private lemma card_range_filter_eq {N : ℕ} (p : ℕ → Prop) [DecidablePred p] :
    #{i ∈ range N | p i} = #{i : Fin N | p i} := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [mem_filter, mem_range, Finset.mem_map, mem_univ, true_and, Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hi, hp⟩
    exact ⟨⟨i, hi⟩, hp, rfl⟩
  · rintro ⟨j, hp, rfl⟩
    exact ⟨j.isLt, hp⟩

/-- The joint distribution event in terms of the cell counts of the running minima. -/
private lemma event_iff {Ω : Type*} (τ : ℕ → Ω → ℝ) {k N : ℕ} (hN : k < N)
    (t : Fin (k + 1) → ℝ) (ω : Ω) :
    (∀ m : Fin (k + 1), slowestOrderStatistic τ m N ω ≤ t m) ↔
      ∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m),
        #{i : Fin N | cell (tmin t) (τ i ω) = some m'} ≤ m := by
  have hcount : ∀ m : Fin (k + 1), #{i ∈ range N | tmin t m < τ i ω} =
      ∑ m' ∈ univ.filter (· ≤ m), #{i : Fin N | cell (tmin t) (τ i ω) = some m'} := by
    intro m
    rw [card_range_filter_eq, card_eq_sum_card_fiberwise
      (f := fun i : Fin N => cell (tmin t) (τ i ω)) (t := (univ.filter (· ≤ m)).image some)]
    · rw [sum_image fun _ _ _ _ h => Option.some_injective _ h]
      refine sum_congr rfl fun j hj => ?_
      congr 1
      ext i
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      exact (lt_iff_exists_cell (tmin_antitone t) _ m).2 ⟨j, (mem_filter.1 hj).2, h⟩
    · intro i hi
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi
      obtain ⟨j, hj, h⟩ := (lt_iff_exists_cell (tmin_antitone t) _ m).1 hi
      simp [h, hj]
  constructor
  · intro h m
    rw [← hcount, ← slowestOrderStatistic_le_iff τ (m.isLt.trans_le hN)]
    obtain ⟨m', hm', heq⟩ := exists_mem_eq_inf' (⟨0, by simp⟩ : (univ.filter (· ≤ m)).Nonempty) t
    rw [tmin, heq]
    exact (slowestOrderStatistic_antitone τ (mem_filter.1 hm').2 (m.isLt.trans_le hN) ω).trans
      (h m')
  · intro h m
    have := (slowestOrderStatistic_le_iff τ (m.isLt.trans_le hN) ω (tmin t m)).2
      ((hcount m).trans_le (h m))
    exact this.trans (inf'_le _ (by simp))

private lemma mul_survival_tmin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) {k : ℕ} (u : Fin (k + 1) → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (m : Fin (k + 1)) :
    c * (P {ω | tmin u m < X ω}).toReal =
      (univ.filter (· ≤ m)).sup' ⟨0, by simp⟩ (fun m' => c * (P {ω | u m' < X ω}).toReal) := by
  obtain ⟨m', hm', heq⟩ :=
    exists_mem_eq_inf' (⟨0, by simp⟩ : (univ.filter (· ≤ m)).Nonempty) u
  have h : tmin u m = u m' := heq
  rw [h]
  refine le_antisymm (le_sup' (fun m' => c * (P {ω | u m' < X ω}).toReal) hm')
    (sup'_le _ _ fun b hb => ?_)
  refine mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)) hc
  have : u m' ≤ u b := by
    rw [← h]
    exact inf'_le _ hb
  exact this.trans_lt hω

private lemma tendsto_mul_survival_tmin {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (X : Ω → ℝ) {k : ℕ} (t : ℕ → Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℝ)
    (hlim : ∀ m, Tendsto (fun N : ℕ => (N : ℝ) * (P {ω | t N m < X ω}).toReal) atTop
      (𝓝 (e m))) (m : Fin (k + 1)) :
    Tendsto (fun N : ℕ => (N : ℝ) * (P {ω | tmin (t N) m < X ω}).toReal) atTop
      (𝓝 (partialSups e m)) := by
  simp_rw [mul_survival_tmin P X _ (Nat.cast_nonneg _)]
  have hps : partialSups e m = (Finset.univ.filter (· ≤ m)).sup' ⟨0, by simp⟩ e :=
    le_antisymm (partialSups_le _ _ _ fun j hj => Finset.le_sup' e (by simpa using hj))
      (Finset.sup'_le _ _ fun j hj => le_partialSups_of_le e (by simpa using hj))
  rw [hps]
  exact Tendsto.finset_sup'_nhds_apply _ fun m' _ => hlim m'

private lemma cell_zero_preimage {k : ℕ} (v : Fin (k + 1) → ℝ) :
    cell v ⁻¹' {some 0} = {x | v 0 < x} := by
  ext x
  simp [cell_eq_some_iff]

private lemma cell_some_preimage {k : ℕ} {v : Fin (k + 1) → ℝ} (hv : Antitone v)
    (j : Fin (k + 1)) (hj : (j : ℕ) ≠ 0) :
    cell v ⁻¹' {some j} = {x | v j < x} \ {x | v ⟨j - 1, by omega⟩ < x} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, cell_eq_some_iff, Set.mem_sdiff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2 _ (by rw [Fin.lt_def]; simp only; omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j' hj' hlt => h2 ((hv ?_).trans_lt hlt)⟩
    rw [Fin.lt_def] at hj'
    rw [Fin.le_def]
    simp only
    omega

theorem tendsto_joint_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (τ : ℕ → Ω → ℝ) (hτ : ∀ i, Measurable (τ i))
    (hindep : iIndepFun τ P) (hident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (k : ℕ)
    (t : ℕ → Fin (k + 1) → ℝ) (e : Fin (k + 1) → ℝ)
    (hlim : ∀ m, Tendsto (fun N : ℕ => (N : ℝ) * (P {ω | t N m < τ 0 ω}).toReal) atTop
      (𝓝 (e m))) :
    Tendsto (fun N : ℕ =>
      (P {ω | ∀ m : Fin (k + 1), slowestOrderStatistic τ m N ω ≤ t N m}).toReal) atTop
      (𝓝 (poissonCountProb k e)) := by
  set r : ℕ → Option (Fin (k + 1)) → ℝ :=
    fun N b => (P (τ 0 ⁻¹' (cell (tmin (t N)) ⁻¹' {b}))).toReal with hr_def
  have hsum : ∀ N, r N none = 1 - ∑ j, r N (some j) := by
    intro N
    have h := sum_measure_preimage_singleton (μ := P) (univ : Finset (Option (Fin (k + 1))))
      (f := cell (tmin (t N)) ∘ τ 0) fun b _ => hτ 0 (measurableSet_cell _ b)
    rw [coe_univ, Set.preimage_univ, measure_univ] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sum fun b _ => measure_ne_top _ _, Fintype.sum_option,
      ENNReal.toReal_one] at h'
    simp only [Set.preimage_comp] at h'
    simp only [hr_def]
    linarith
  have hr : ∀ j, Tendsto (fun N : ℕ => (N : ℝ) * r N (some j)) atTop
      (𝓝 (poissonIncrement e j)) := by
    intro j
    have hT := tendsto_mul_survival_tmin P (τ 0) t e hlim
    unfold poissonIncrement
    split_ifs with hj
    · have : j = 0 := Fin.ext hj
      subst this
      rw [sub_zero]
      refine (hT 0).congr fun N => ?_
      simp only [hr_def]
      rw [cell_zero_preimage]
      rfl
    · refine ((hT j).sub (hT ⟨j - 1, by omega⟩)).congr fun N => ?_
      simp only [hr_def]
      have hsub : {ω | tmin (t N) ⟨j - 1, by omega⟩ < τ 0 ω} ⊆ {ω | tmin (t N) j < τ 0 ω} :=
        fun ω hω => lt_of_le_of_lt (tmin_antitone _ (by rw [Fin.le_def]; simp only; omega)) hω
      have hmeas : MeasurableSet {ω | tmin (t N) ⟨j - 1, by omega⟩ < τ 0 ω} :=
        measurableSet_lt measurable_const (hτ 0)
      rw [cell_some_preimage (tmin_antitone _) j hj, Set.preimage_sdiff]
      have := measureReal_sdiff (μ := P) hsub hmeas
      simp only [measureReal_def] at this
      rw [← mul_sub]
      exact congrArg _ this.symm
  have hP : poissonCountProb k e = ∑ n ∈ univ.filter (fun n : Fin (k + 1) → Fin (k + 1) =>
        ∀ m : Fin (k + 1), ∑ m' ∈ univ.filter (· ≤ m), (n m' : ℕ) ≤ m),
      ∏ j, Real.exp (-poissonIncrement e j) * poissonIncrement e j ^ (n j : ℕ) /
        ((n j : ℕ).factorial : ℝ) :=
    rfl
  rw [hP]
  refine (tendsto_finsetSum _ fun n _ =>
    tendsto_term r (poissonIncrement e) hsum hr (fun j => (n j : ℕ))).congr' ?_
  filter_upwards [eventually_gt_atTop k] with N hN
  rw [← sum_good_eq (r N)]
  have hset : {ω | ∀ m : Fin (k + 1), slowestOrderStatistic τ m N ω ≤ t N m} =
      {ω | (fun σ : Fin N → Option (Fin (k + 1)) => ∀ m : Fin (k + 1),
        ∑ m' ∈ univ.filter (· ≤ m), #{i | σ i = some m'} ≤ m)
          (fun i => cell (tmin (t N)) (τ i ω))} := by
    ext ω
    exact event_iff τ hN (t N) ω
  rw [hset, measure_cells_eq P τ hτ hindep hident (cell (tmin (t N))) (measurableSet_cell _) N
    (fun σ : Fin N → Option (Fin (k + 1)) => ∀ m : Fin (k + 1),
      ∑ m' ∈ univ.filter (· ≤ m), #{i | σ i = some m'} ≤ m)]

end WantedExt.Biology.SlowestFirstPassageWanted
