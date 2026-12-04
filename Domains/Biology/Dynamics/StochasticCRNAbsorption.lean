/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNRegeneration

/-!
# Absorption of stochastic reaction networks: a Foster–Lyapunov criterion

Scratch version.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace Domains.Biology.Dynamics.StochasticCRNAbsorption

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration

section MaximumPrinciple

variable {X ι : Type*} [Fintype ι] {o : X} {next : X → ι → X} {w : X → ι → ℝ} {L : X → ℕ}

/-- If `f ≤ W` everywhere and `W ≤ ∑ᵢ wᵢ f(nextᵢ)` at a state where the weights are a
probability vector, then `f(nextᵢ) = W` for every move of positive weight. -/
private theorem eq_of_le_average (hw0 : ∀ x i, 0 ≤ w x i) {x : X} (hw1 : ∑ i, w x i = 1)
    {f : X → ℝ} {W : ℝ} (hf : ∀ y, f y ≤ W) (hW : W ≤ ∑ i, w x i * f (next x i)) {i : ι}
    (hi : 0 < w x i) : f (next x i) = W := by
  have hsum : ∑ j, w x j * (W - f (next x j)) = 0 := by
    have h0 : 0 ≤ ∑ j, w x j * (W - f (next x j)) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw0 x j) (by linarith [hf (next x j)])
    have h1 : ∑ j, w x j * (W - f (next x j)) = W - ∑ j, w x j * f (next x j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
    mul_nonneg (hw0 x j) (by linarith [hf (next x j)])).1 hsum i (Finset.mem_univ i)
  have := (mul_eq_zero.1 this).resolve_left hi.ne'
  linarith

/-- **Descent.** If `f ≤ W` everywhere and every state where `f = W` is not `o` and has the
sub-mean property `W ≤ ∑ᵢ wᵢ f(nextᵢ)`, then, since some move of positive weight lowers `L`,
`f` never reaches `W`. -/
private theorem ne_of_descent (hw0 : ∀ x i, 0 ≤ w x i) (hw1 : ∀ x, x ≠ o → ∑ i, w x i = 1)
    (hdown : ∀ x, x ≠ o → ∃ i, 0 < w x i ∧ L (next x i) < L x) {f : X → ℝ} {W : ℝ}
    (hf : ∀ y, f y ≤ W) (hsub : ∀ x, f x = W → x ≠ o ∧ W ≤ ∑ i, w x i * f (next x i))
    (x : X) : f x ≠ W := by
  suffices h : ∀ n, ∀ x, L x = n → f x ≠ W from h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx hfx
    obtain ⟨hxo, hW⟩ := hsub x hfx
    obtain ⟨i, hi, hLi⟩ := hdown x hxo
    exact ih _ (hx ▸ hLi) (next x i) rfl (eq_of_le_average hw0 (hw1 x hxo) hf hW hi)

/-- **A maximum principle.** Let the moves `nextᵢ` from each state `x ≠ o` have weights
`wᵢ(x)` forming a probability vector, some move of positive weight lowering the level `L`, whose
sublevel sets are finite, and let the level be a supermartingale, `∑ᵢ wᵢ(x) L(nextᵢ x) ≤ L x`,
at every level `≥ m`. Then every `g` with `0 ≤ g ≤ 1`, `g o = 0` and `g x = ∑ᵢ wᵢ(x) g(nextᵢ x)`
for `x ≠ o` vanishes. -/
private theorem eq_zero_of_harmonic (hw0 : ∀ x i, 0 ≤ w x i)
    (hw1 : ∀ x, x ≠ o → ∑ i, w x i = 1) (hL : ∀ n, {x | L x ≤ n}.Finite)
    (hdown : ∀ x, x ≠ o → ∃ i, 0 < w x i ∧ L (next x i) < L x) {m : ℕ}
    (hdrift : ∀ x, x ≠ o → m ≤ L x → ∑ i, w x i * (L (next x i) : ℝ) ≤ L x)
    {g : X → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hgo : g o = 0)
    (hharm : ∀ x, x ≠ o → g x = ∑ i, w x i * g (next x i)) (x : X) : g x = 0 := by
  classical
  -- the maximum `c` of `g` over the finite set `T = {L ≤ m} ∪ {o}`
  set T : Finset X := insert o (hL m).toFinset with hT
  have hTne : T.Nonempty := ⟨o, Finset.mem_insert_self _ _⟩
  set c := T.sup' hTne g with hc
  have hgc : ∀ y ∈ T, g y ≤ c := fun y hy => Finset.le_sup' g hy
  have hc0 : 0 ≤ c := hgo ▸ hgc o (Finset.mem_insert_self _ _)
  have hmemT : ∀ y, L y ≤ m → y ∈ T := fun y hy =>
    Finset.mem_insert_of_mem ((hL m).mem_toFinset.2 hy)
  -- step 1: `g ≤ c + ε L` for every `ε > 0`
  have hstep1 : ∀ ε : ℝ, 0 < ε → ∀ y, g y - ε * L y ≤ c := by
    intro ε hε
    by_contra hcon
    push_neg at hcon
    obtain ⟨y₀, hy₀⟩ := hcon
    set f : X → ℝ := fun y => g y - ε * L y with hfdef
    -- the states with `f > c` lie in a finite sublevel set of `L`
    obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / ε < N := exists_nat_gt (1 / ε)
    have hE : ∀ y, c < f y → L y ≤ N := fun y hy => by
      have h1 : ε * L y < 1 := by have := hg1 y; simp only [hfdef] at hy; linarith
      have h2 : (L y : ℝ) < N := by
        rw [div_lt_iff₀ hε] at hN
        nlinarith
      exact_mod_cast h2.le
    set E : Finset X := (hL N).toFinset.filter fun y => c < f y
    have hy₀E : y₀ ∈ E := Finset.mem_filter.2 ⟨(hL N).mem_toFinset.2 (hE y₀ hy₀), hy₀⟩
    obtain ⟨xs, hxsE, hxs⟩ := E.exists_max_image f ⟨y₀, hy₀E⟩
    set W := f xs
    have hcW : c < W := (Finset.mem_filter.1 hxsE).2
    have hfW : ∀ y, f y ≤ W := fun y => by
      by_cases hy : c < f y
      · exact hxs y (Finset.mem_filter.2 ⟨(hL N).mem_toFinset.2 (hE y hy), hy⟩)
      · linarith
    refine ne_of_descent hw0 hw1 hdown hfW (fun z hz => ?_) xs rfl
    have hzT : z ∉ T := fun hzT => by
      have := hgc z hzT
      have : 0 ≤ ε * L z := by positivity
      simp only [hfdef] at hz
      linarith
    have hzo : z ≠ o := fun h => hzT (h ▸ Finset.mem_insert_self _ _)
    have hzm : m ≤ L z := by
      by_contra h
      exact hzT (hmemT z (by omega))
    refine ⟨hzo, ?_⟩
    have hd := hdrift z hzo hzm
    have hh := hharm z hzo
    calc W = g z - ε * L z := hz.symm
      _ ≤ ∑ i, w z i * g (next z i) - ε * ∑ i, w z i * (L (next z i) : ℝ) := by
        rw [← hh]; nlinarith
      _ = ∑ i, w z i * f (next z i) := by
        simp only [hfdef, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
  -- step 2: `g ≤ c`
  have hgle : ∀ y, g y ≤ c := fun y => by
    by_contra h
    push_neg at h
    have hpos : 0 < g y - c := by linarith
    have := hstep1 ((g y - c) / (2 * ((L y : ℝ) + 1))) (by positivity) y
    have hL0 : (0 : ℝ) ≤ L y := Nat.cast_nonneg _
    have : (g y - c) / (2 * ((L y : ℝ) + 1)) * L y ≤ (g y - c) / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- step 3: `c = 0`
  have hc_eq : c = 0 := by
    by_contra hne
    have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hne)
    obtain ⟨x₀, -, hx₀⟩ := Finset.exists_mem_eq_sup' hTne g
    refine ne_of_descent hw0 hw1 hdown hgle (fun z hz => ?_) x₀ hx₀.symm
    have hzo : z ≠ o := fun h => by rw [h, hgo] at hz; linarith
    exact ⟨hzo, (hharm z hzo) ▸ hz.ge⟩
  exact le_antisymm (hc_eq ▸ hgle x) (hg0 x)

end MaximumPrinciple

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

open scoped Classical in
theorem tsum_jumpPMF_mul (M : StochasticCRN S ρ) {x : S → ℕ} (hx : M.totalRate x ≠ 0)
    (h : (S → ℕ) → ℝ≥0∞) :
    ∑' y, M.jumpPMF x y * h y =
      ∑ r, ENNReal.ofReal (M.propensity r x / M.totalRate x) * h (M.jump r x) := by
  rw [StochasticCRN.jumpPMF, dif_neg hx]
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tsum_eq_single (M.jump r x) fun y hy => by simp [hy]]
  simp [StochasticCRN.reactionPMF]

/-- **Almost-sure absorption of a stochastic reaction network (Foster–Lyapunov).** -/
theorem hitProb_eq_one_of_drift (M : StochasticCRN S ρ) {o : S → ℕ} (L : (S → ℕ) → ℕ)
    (hL : ∀ n, {x | L x ≤ n}.Finite)
    (hdown : ∀ x, x ≠ o → ∃ r, 0 < M.propensity r x ∧ L (M.jump r x) < L x) {m : ℕ}
    (hdrift : ∀ x, m ≤ L x → M.generator (fun y => (L y : ℝ)) x ≤ 0) (x : S → ℕ) :
    hitProb M.jumpPMF o x = 1 := by
  set h : (S → ℕ) → ℝ≥0∞ := fun y => hitProb M.jumpPMF o y with hhdef
  have hle : ∀ y, h y ≤ 1 := fun y => prob_le_one
  have hne : ∀ y, h y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (hle y)
  have ho : h o = 1 := by
    simp only [hhdef, hitProb]
    have : {ω : ℕ → ((S → ℕ) → S → ℕ) × ℝ | ∃ n, ctmcJumpChain o ω n = o} = Set.univ :=
      Set.eq_univ_of_forall fun ω => ⟨0, rfl⟩
    rw [this, measure_univ]
  have hT : ∀ y, y ≠ o → 0 < M.totalRate y := fun y hy => by
    obtain ⟨r, hr, -⟩ := hdown y hy
    exact lt_of_lt_of_le hr (Finset.single_le_sum (f := fun r => M.propensity r y)
      (fun r _ => M.propensity_nonneg r y) (Finset.mem_univ r))
  set wt : (S → ℕ) → ρ → ℝ := fun y r => M.propensity r y / M.totalRate y with hwt
  have hw0 : ∀ y r, 0 ≤ wt y r := fun y r =>
    div_nonneg (M.propensity_nonneg r y) (M.totalRate_nonneg y)
  have hw1 : ∀ y, y ≠ o → ∑ r, wt y r = 1 := fun y hy => by
    simp only [hwt, ← Finset.sum_div]
    exact div_self (hT y hy).ne'
  -- the real hitting probabilities are harmonic off `o`
  have hharm : ∀ y, y ≠ o → (h y).toReal = ∑ r, wt y r * (h (M.jump r y)).toReal := fun y hy => by
    have h1 := hitProb_eq M.jumpPMF hy
    rw [tsum_jumpPMF_mul M (hT y hy).ne'] at h1
    change h y = _ at h1
    rw [h1, ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hne _)]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw0 y r)]
  set g : (S → ℕ) → ℝ := fun y => 1 - (h y).toReal with hgdef
  have hg := eq_zero_of_harmonic (next := fun y r => M.jump r y) (w := wt) hw0 hw1 hL
    (fun y hy => by
      obtain ⟨r, hr, hLr⟩ := hdown y hy
      exact ⟨r, div_pos hr (hT y hy), hLr⟩)
    (m := m) (fun y hy hmy => by
      have hd := hdrift y hmy
      simp only [StochasticCRN.generator, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hd
      simp only [hwt, div_mul_eq_mul_div, ← Finset.sum_div]
      rw [div_le_iff₀ (hT y hy)]
      unfold StochasticCRN.totalRate
      linarith)
    (g := g) (fun y => by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (hle y)
      rw [ENNReal.toReal_one] at this
      simp only [hgdef]; linarith)
    (fun y => by simp only [hgdef]; linarith [ENNReal.toReal_nonneg (a := h y)])
    (by simp only [hgdef, ho, ENNReal.toReal_one, sub_self])
    (fun y hy => by
      simp only [hgdef, hharm y hy, mul_sub, Finset.sum_sub_distrib, mul_one, hw1 y hy])
    x
  have : (h x).toReal = 1 := by simp only [hgdef] at hg; linarith
  change h x = 1
  rw [← ENNReal.ofReal_toReal (hne x), this, ENNReal.ofReal_one]

/-- **Absorption of the path.** -/
theorem ae_exists_forall_path_eq (M : StochasticCRN S ρ) {o x₀ : S → ℕ}
    (ho : M.totalRate o = 0) (h : hitProb M.jumpPMF o x₀ = 1) :
    ∀ᵐ ω ∂M.inputMeasure, ∃ t₀, ∀ t, t₀ ≤ t → M.path x₀ ω t = o := by
  have hhit : ∀ᵐ ω ∂M.inputMeasure, ∃ n, ctmcJumpChain x₀ ω n = o := by
    rw [ae_iff_measure_eq (measurableSet_hit o x₀).nullMeasurableSet, measure_univ]
    exact h
  have hjo : M.jumpPMF o = PMF.pure o := by simp [StochasticCRN.jumpPMF, ho]
  have habs : ∀ᵐ ω ∂M.inputMeasure, ∀ k, (ω k).1 o = o := by
    rw [ae_all_iff]
    intro k
    have hF : Measurable fun ω : ℕ → ((S → ℕ) → S → ℕ) × ℝ => (ω k).1 o :=
      (measurable_pi_apply o).comp (measurable_pi_apply k).fst
    have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hlaw : M.inputMeasure.map (fun ω => (ω k).1 o) = (M.jumpPMF o).toMeasure := by
      have h1 : (fun ω : ℕ → ((S → ℕ) → S → ℕ) × ℝ => (ω k).1 o) =
          (fun ξ : (S → ℕ) → S → ℕ => ξ o) ∘ Prod.fst ∘ fun ω => ω k := rfl
      rw [h1, ← Measure.map_map (measurable_pi_apply o)
          (measurable_fst.comp (measurable_pi_apply k)),
        ← Measure.map_map measurable_fst (measurable_pi_apply k)]
      simp only [StochasticCRN.inputMeasure, JumpHold.inputMeasure]
      rw [Measure.infinitePi_map_eval, JumpHold.stepMeasure, Measure.map_fst_prod, measure_univ,
        one_smul, Measure.infinitePi_map_eval]
    rw [ae_iff]
    have hset : {ω : ℕ → ((S → ℕ) → S → ℕ) × ℝ | ¬ (ω k).1 o = o} =
        (fun ω => (ω k).1 o) ⁻¹' {o}ᶜ := by ext; simp
    rw [hset, ← Measure.map_apply hF (measurableSet_singleton o).compl, hlaw, hjo,
      PMF.toMeasure_pure, Measure.dirac_apply' _ (measurableSet_singleton o).compl]
    simp
  filter_upwards [hhit, habs, JumpHold.ae_clock_nonneg M.jumpPMF,
    JumpHold.ae_tendsto_sum_clock M.jumpPMF] with ω hn hω hE hsum
  obtain ⟨n, hn⟩ := hn
  have hstay : ∀ k, n ≤ k → ctmcJumpChain x₀ ω k = o := by
    intro k hk
    induction k with
    | zero => obtain rfl : n = 0 := by omega
              exact hn
    | succ k ih =>
      rcases Nat.lt_or_ge k n with hkn | hkn
      · obtain rfl : n = k + 1 := by omega
        exact hn
      · show (ω k).1 (ctmcJumpChain x₀ ω k) = o
        rw [ih hkn, hω k]
  have hq : ∀ y, 0 < M.holdRate y := M.holdRate_pos
  have hqo : M.holdRate o = 1 := by simp [StochasticCRN.holdRate, ho]
  have hTlow : ∀ k, ∑ j ∈ range k, (ω j).2 - ∑ j ∈ range n, (ω j).2 ≤
      JumpHold.jumpTime M.holdRate x₀ ω k := fun k => by
    have hle : ∑ j ∈ range k, (ω j).2 ≤
        ∑ j ∈ range k, (if j < n then (ω j).2 else 0) + JumpHold.jumpTime M.holdRate x₀ ω k := by
      rw [JumpHold.jumpTime, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [JumpHold.holdingTime]
      split_ifs with hj
      · have := div_nonneg (hE j) (hq (ctmcJumpChain x₀ ω j)).le
        linarith
      · rw [hstay j (by omega), hqo, div_one, zero_add]
    have hle2 : ∑ j ∈ range k, (if j < n then (ω j).2 else 0) ≤ ∑ j ∈ range n, (ω j).2 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hE j
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact hj.2
    linarith
  have hT : Tendsto (JumpHold.jumpTime M.holdRate x₀ ω) atTop atTop :=
    tendsto_atTop_mono hTlow (by
      simpa [sub_eq_add_neg] using
        tendsto_atTop_add_const_right atTop (-∑ j ∈ range n, (ω j).2) hsum)
  refine ⟨JumpHold.jumpTime M.holdRate x₀ ω n, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (JumpHold.jumpTime_nonneg hq hE x₀ n).trans ht
  obtain ⟨k, hk1, hk2⟩ := exists_jumpTime_le_lt hT ht0
  have hkn : n ≤ k := by
    by_contra hlt
    push_neg at hlt
    have := jumpTime_mono (x := x₀) hq hE (Nat.succ_le_of_lt hlt)
    linarith
  rw [StochasticCRN.path, JumpHold.path_eq_ctmcJumpChain hq hE hk1 hk2, hstay k hkn]

end Domains.Biology.Dynamics.StochasticCRNAbsorption
