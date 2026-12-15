/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIR
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw

/-!
# The final size of the SIR epidemic is read off a finite jump prefix

On a fixed multigraph with `n` vertices, every transition of the SIR epidemic either infects a
susceptible vertex or removes an infective one, so the potential `2 S + I` drops by one at each
real jump and the chain is absorbed after at most `2 n` jumps. Hence, almost surely, the final
number `S_∞` of susceptibles is the number of susceptibles after the first `2 n` jumps of the jump
chain, and so after the first `3 n` jumps, the convenient bound the statements below use.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {n : ℕ}

/-! ### Counts after one change of state -/

-- Changing the state of one vertex changes the count of state `c` by at most one, as
-- `count c (update x i v) + [x i = c] = count c x + [v = c]`.
theorem count_update_add (x : Fin n → Fin 3) (i : Fin n) (v c : Fin 3) :
    count c (Function.update x i v) + (if x i = c then 1 else 0) =
      count c x + (if v = c then 1 else 0) := by
  classical
  unfold count
  rw [card_filter, card_filter, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_univ i)]
  have hrest : ∑ j ∈ univ.erase i, (if Function.update x i v j = c then 1 else 0) =
      ∑ j ∈ univ.erase i, (if x j = c then 1 else 0) :=
    sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [hrest, Function.update_self]
  omega

theorem count_le (c : Fin 3) (x : Fin n → Fin 3) : count c x ≤ n := by
  unfold count
  exact (card_filter_le _ _).trans (by simp)

-- The potential `2 S + I`.
def sirPotential (x : Fin n → Fin 3) : ℕ := 2 * count 0 x + count 1 x

theorem sirPotential_le (x : Fin n → Fin 3) : sirPotential x ≤ 3 * n := by
  unfold sirPotential
  have := count_le 0 x
  have := count_le 1 x
  omega

/-! ### The jumps of the SIR chain -/

variable {M : Fin n → Fin n → ℕ} {β ρ : ℝ}

/-- A transition with nonzero rate infects a susceptible vertex or removes an infective one. -/
private theorem exists_of_jumpRate_ne_zero {x y : Fin n → Fin 3} (h : jumpRate M β ρ x y ≠ 0) :
    (∃ i, x i = 0 ∧ y = Function.update x i 1) ∨ (∃ i, x i = 1 ∧ y = Function.update x i 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  apply h
  unfold jumpRate
  refine sum_eq_zero fun i _ => ?_
  rw [ite_eq_right (fun hh => h1 i hh.1 hh.2), ite_eq_right (fun hh => h2 i hh.1 hh.2), add_zero]

/-- Without infectives no transition has positive rate, so the state is absorbing. -/
private theorem sirRateMatrix_self_eq_zero_of_count_one {x : Fin n → Fin 3} (hx : count 1 x = 0) :
    sirRateMatrix M β ρ x x = 0 := by
  have hnone : ∀ j, x j ≠ 1 := by
    intro j hj
    have : j ∈ univ.filter fun i => x i = 1 := by simp [hj]
    unfold count at hx
    rw [card_eq_zero] at hx
    simp [hx] at this
  have hz : ∀ z, jumpRate M β ρ x z = 0 := by
    intro z
    unfold jumpRate
    refine sum_eq_zero fun i _ => ?_
    have hinf : ∑ j, (if x j = 1 then (M i j : ℝ) else 0) = 0 :=
      sum_eq_zero fun j _ => ite_eq_right (hnone j)
    rw [hinf, mul_zero]
    simp [hnone i]
  simp [sirRateMatrix, hz]

-- The steps that the jump matrix of the SIR chain allows: an absorbing state stays put, and
-- otherwise one vertex goes from susceptible to infective or from infective to recovered.
theorem sir_step_cases {x y : Fin n → Fin 3}
    (h : ctmcJumpMatrix (sirRateMatrix M β ρ) x y ≠ 0) :
    (sirRateMatrix M β ρ x x = 0 ∧ y = x) ∨
      (sirRateMatrix M β ρ x x ≠ 0 ∧
        ((∃ i, x i = 0 ∧ y = Function.update x i 1) ∨
          (∃ i, x i = 1 ∧ y = Function.update x i 2))) := by
  unfold ctmcJumpMatrix at h
  by_cases h0 : sirRateMatrix M β ρ x x = 0
  · rw [ite_eq_left h0] at h
    refine Or.inl ⟨h0, ?_⟩
    by_contra hne
    exact h (ite_eq_right (Ne.symm hne))
  · rw [ite_eq_right h0] at h
    refine Or.inr ⟨h0, ?_⟩
    by_cases hxy : x = y
    · exact absurd (ite_eq_left hxy) h
    · rw [ite_eq_right hxy] at h
      have hQ : sirRateMatrix M β ρ x y ≠ 0 := fun hz => h (by rw [hz, zero_div])
      have : sirRateMatrix M β ρ x y = jumpRate M β ρ x y := by
        simp [sirRateMatrix, Ne.symm hxy]
      exact exists_of_jumpRate_ne_zero (this ▸ hQ)

-- A real step lowers the potential `2 S + I` by one and does not raise `S`.
theorem sir_real_step {x y : Fin n → Fin 3}
    (h : (∃ i, x i = 0 ∧ y = Function.update x i 1) ∨
      (∃ i, x i = 1 ∧ y = Function.update x i 2)) :
    sirPotential y + 1 = sirPotential x ∧ count 0 y ≤ count 0 x := by
  unfold sirPotential
  rcases h with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have h0 := count_update_add x i 1 0
    have h1 := count_update_add x i 1 1
    simp [hi] at h0 h1
    omega
  · have h0 := count_update_add x i 2 0
    have h1 := count_update_add x i 2 1
    simp [hi] at h0 h1
    omega

/-! ### Absorption within `2 n` jumps along a valid chain -/

/-- Along a sequence of states whose first `K` steps are allowed by the jump matrix, with
`K ≥ 2 S_0 + I_0`, some state `Y m₀`, `m₀ ≤ K`, is absorbing; the chain stays there up to `K`;
and the susceptible count does not increase before it. -/
private theorem exists_absorbing_of_valid (Y : ℕ → Fin n → Fin 3) (K : ℕ)
    (hK : sirPotential (Y 0) ≤ K)
    (hv : ∀ m < K, ctmcJumpMatrix (sirRateMatrix M β ρ) (Y m) (Y (m + 1)) ≠ 0) :
    ∃ m₀ ≤ K, sirRateMatrix M β ρ (Y m₀) (Y m₀) = 0 ∧
      (∀ m < m₀, sirRateMatrix M β ρ (Y m) (Y m) ≠ 0) ∧
      (∀ m ≤ m₀, count 0 (Y m₀) ≤ count 0 (Y m)) ∧
      (∀ m, m₀ ≤ m → m ≤ K → Y m = Y m₀) := by
  classical
  -- before any absorbing state, the potential drops by one per step
  have hdrop : ∀ m ≤ K, (∀ j < m, sirRateMatrix M β ρ (Y j) (Y j) ≠ 0) →
      sirPotential (Y m) + m = sirPotential (Y 0) ∧ ∀ j ≤ m, count 0 (Y m) ≤ count 0 (Y j) := by
    intro m
    induction m with
    | zero => intro _ _; exact ⟨by simp, fun j hj => by rw [Nat.le_zero.mp hj]⟩
    | succ m ih =>
      intro hm hnz
      obtain ⟨ih1, ih2⟩ := ih (by omega) fun j hj => hnz j (by omega)
      rcases sir_step_cases (hv m (by omega)) with ⟨habs, -⟩ | ⟨-, hstep⟩
      · exact absurd habs (hnz m (by omega))
      · obtain ⟨hp, hc⟩ := sir_real_step hstep
        refine ⟨by omega, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hj | rfl
        · exact hc.trans (ih2 j (by omega))
        · exact le_rfl
  have hex : ∃ m, m ≤ K ∧ sirRateMatrix M β ρ (Y m) (Y m) = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨h1, -⟩ := hdrop K le_rfl fun j hj => hno j hj.le
    have hp0 : sirPotential (Y K) = 0 := by omega
    have hc1 : count 1 (Y K) = 0 := by unfold sirPotential at hp0; omega
    exact hno K le_rfl (sirRateMatrix_self_eq_zero_of_count_one hc1)
  set m₀ := Nat.find hex with hm₀
  have hspec := Nat.find_spec hex
  have hmin : ∀ m < m₀, sirRateMatrix M β ρ (Y m) (Y m) ≠ 0 := fun m hm habs =>
    Nat.find_min hex hm ⟨(hm.trans_le hspec.1).le, habs⟩
  refine ⟨m₀, hspec.1, hspec.2, hmin, (hdrop m₀ hspec.1 hmin).2, ?_⟩
  -- after the absorbing state the chain stays put
  intro m hm hmK
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have ih' := ih (by omega)
    rcases sir_step_cases (hv m (by omega)) with ⟨-, hy⟩ | ⟨hnz, -⟩
    · rw [hy, ih']
    · rw [ih'] at hnz
      exact absurd hspec.2 hnz

/-! ### The path visits the absorbing state and nothing below it -/

variable {x₀ : Fin n → Fin 3} {ω : ℕ → ((Fin n → Fin 3) → (Fin n → Fin 3)) × ℝ}

/-- If the first `K` steps of the jump chain are allowed by the jump matrix and
`K ≥ 2 S_0 + I_0`, the final number of susceptibles on the path is the number after `K` jumps. -/
private theorem finalSusceptible_ctmcPath_eq (K : ℕ) (hK : sirPotential x₀ ≤ K)
    (hv : ∀ m < K, ctmcJumpMatrix (sirRateMatrix M β ρ) (ctmcJumpChain x₀ ω m)
      (ctmcJumpChain x₀ ω (m + 1)) ≠ 0) :
    finalSusceptible (ctmcPath (sirRateMatrix M β ρ) x₀ ω) =
      count 0 (ctmcJumpChain x₀ ω K) := by
  set Q := sirRateMatrix M β ρ
  set Y := ctmcJumpChain x₀ ω
  obtain ⟨m₀, hm₀K, habs, hnz, hmono, hstay⟩ :=
    exists_absorbing_of_valid (M := M) (β := β) (ρ := ρ) Y K hK hv
  have hYK : Y K = Y m₀ := hstay K hm₀K le_rfl
  rw [hYK]
  -- jump times: finite up to `m₀`, infinite after it
  have hhold_fin : ∀ m < m₀, ctmcHoldingTime Q x₀ ω m ≠ ∞ := by
    intro m hm
    simp only [ctmcHoldingTime]
    split_ifs with h
    · exact absurd h (hnz m hm)
    · exact ENNReal.ofReal_ne_top
  have hT_fin : ctmcJumpTime Q x₀ ω m₀ ≠ ∞ := by
    unfold ctmcJumpTime
    exact ENNReal.sum_ne_top.mpr fun m hm => hhold_fin m (mem_range.mp hm)
  have hT_top : ctmcJumpTime Q x₀ ω (m₀ + 1) = ∞ := by
    unfold ctmcJumpTime
    rw [sum_range_succ]
    have : ctmcHoldingTime Q x₀ ω m₀ = ∞ := by
      simp only [ctmcHoldingTime]
      exact ite_eq_left habs
    rw [this, add_top]
  -- every value of the path is some `Y m` with `m ≤ m₀`
  have hval : ∀ t : ℝ≥0, ∃ m ≤ m₀, ctmcPath Q x₀ ω t = Y m := by
    intro t
    classical
    have hex : ∃ k, (t : ℝ≥0∞) < ctmcJumpTime Q x₀ ω (k + 1) := ⟨m₀, by rw [hT_top]; simp⟩
    refine ⟨Nat.find hex, Nat.find_min' hex (by rw [hT_top]; simp), ?_⟩
    simp only [ctmcPath, hex, dite_true]
    rfl
  -- the path is at `Y m₀` from the last jump time on
  set t₀ : ℝ≥0 := (ctmcJumpTime Q x₀ ω m₀).toNNReal
  have hat : ctmcPath Q x₀ ω t₀ = Y m₀ := by
    refine ctmcPath_eq_of_mem x₀ ω (n := m₀) ?_ ?_
    · rw [ENNReal.coe_toNNReal hT_fin]
    · rw [hT_top]; simp
  unfold finalSusceptible
  refine le_antisymm ?_ ?_
  · exact (ciInf_le (OrderBot.bddBelow _) t₀).trans (by rw [hat])
  · refine le_ciInf fun t => ?_
    obtain ⟨m, hm, hpt⟩ := hval t
    rw [hpt]
    exact hmono m hm

/-! ### Almost every jump prefix is allowed by the jump matrix -/

section Law

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ}

-- A list charged by the law `ctmcJumpPath hQ k i` of the first `k` jumps has `k + 1` entries,
-- starts at `i`, and each step is allowed by the jump matrix.
theorem chain'_of_ctmcJumpPath_ne_zero (hQ : IsRateMatrix Q) {k : ℕ} {i : ι} {l : List ι}
    (h : ctmcJumpPath hQ k i l ≠ 0) :
    l.length = k + 1 ∧ l.head? = some i ∧ l.IsChain fun a b => ctmcJumpMatrix Q a b ≠ 0 := by
  induction k generalizing i l with
  | zero =>
    have hl : l = [i] := by
      by_contra hne
      exact h (by simp [ctmcJumpPath, PMF.pure_apply, hne])
    subst hl
    simp
  | succ k ih =>
    rw [← PMF.mem_support_iff, ctmcJumpPath_succ, PMF.mem_support_bind_iff] at h
    obtain ⟨j, hj, hl⟩ := h
    rw [PMF.mem_support_map_iff] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    obtain ⟨hlen, hhead, hchain⟩ := ih ((PMF.mem_support_iff _ _).mp hl')
    have hJ : ctmcJumpMatrix Q i j ≠ 0 := by
      intro h0
      apply (PMF.mem_support_iff _ _).mp hj
      simp [IsRateMatrix.ctmcJumpPMF, h0]
    refine ⟨by simp [hlen], by simp, ?_⟩
    rcases l' with _ | ⟨a, l''⟩
    · simp at hlen
    · simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact List.IsChain.cons_cons hJ hchain

variable [MeasurableSpace ι] [DiscreteMeasurableSpace ι]

/-- Almost surely, the first `K` steps of the jump chain are allowed by the jump matrix. -/
private theorem ae_ctmcJumpMatrix_ne_zero (hQ : IsRateMatrix Q) (i : ι) (K : ℕ) :
    ∀ᵐ ω ∂ctmcInputMeasure hQ, ∀ m < K,
      ctmcJumpMatrix Q (ctmcJumpChain i ω m) (ctmcJumpChain i ω (m + 1)) ≠ 0 := by
  classical
  set F : List ι → Bool := fun l => decide (l ∈ (ctmcJumpPath hQ K i).support) with hF
  have hlaw := map_ctmcInputMeasure_comp_ctmcJumpPrefix hQ K i F
  have hmeas := measurable_comp_ctmcJumpPrefix (ι := ι) i K F
  have hnull : ctmcInputMeasure hQ {ω | F (ctmcJumpPrefix i ω K) = false} = 0 := by
    have : {ω | F (ctmcJumpPrefix i ω K) = false} =
        (fun ω => F (ctmcJumpPrefix i ω K)) ⁻¹' {false} := rfl
    rw [this, ← Measure.map_apply hmeas (measurableSet_singleton _), hlaw,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
    refine tsum_eq_zero_iff.mpr fun l => ?_
    by_cases hl : false = F l
    · rw [ite_eq_left hl]
      simpa [F, eq_comm (a := false)] using hl
    · rw [ite_eq_right hl]
  refine measure_mono_null (fun ω hω => ?_) hnull
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hF'
  apply hω
  intro m hm
  have hsupp : ctmcJumpPath hQ K i (ctmcJumpPrefix i ω K) ≠ 0 := by
    have := hF'
    simpa [F] using this
  obtain ⟨-, -, hchain⟩ := chain'_of_ctmcJumpPath_ne_zero hQ hsupp
  simp only [ctmcJumpPrefix, List.isChain_map, List.isChain_range_succ] at hchain
  exact hchain m hm

end Law

/-! ### The final size as a function of the jump prefix -/

variable [MeasurableSpace (Fin n → Fin 3)] [DiscreteMeasurableSpace (Fin n → Fin 3)]

-- **The final size is read off the first `3 n` jumps.** For the SIR epidemic on the
-- multigraph `M` and any property `G` of the final number of susceptibles, the probability that
-- `S_∞` has `G` equals the probability that the number of susceptibles after `3 n` jumps of the
-- jump chain has `G`. (`3 n` is a convenient bound, not a sharp one: the chain is absorbed within
-- `2 S_0 + I_0 ≤ 2 n` jumps.)
theorem ctmcInputMeasure_finalSusceptible (hQ : IsRateMatrix (sirRateMatrix M β ρ))
    (x₀ : Fin n → Fin 3) (G : ℕ → Prop) :
    ctmcInputMeasure hQ {ω | G (finalSusceptible (ctmcPath (sirRateMatrix M β ρ) x₀ ω))} =
      ctmcInputMeasure hQ {ω | G (count 0 (ctmcJumpChain x₀ ω (3 * n)))} := by
  refine measure_congr ?_
  filter_upwards [ae_ctmcJumpMatrix_ne_zero hQ x₀ (3 * n)] with ω hω
  simp only [finalSusceptible_ctmcPath_eq (3 * n) (sirPotential_le x₀) hω]

-- The law of the number of susceptibles after `3 n` jumps, through the prefix law
-- `ctmcJumpPath`.
theorem ctmcInputMeasure_count_ctmcJumpChain (hQ : IsRateMatrix (sirRateMatrix M β ρ))
    (x₀ : Fin n → Fin 3) (G : ℕ → Prop) [DecidablePred G] :
    ctmcInputMeasure hQ {ω | G (count 0 (ctmcJumpChain x₀ ω (3 * n)))} =
      ∑' l : List (Fin n → Fin 3),
        if G (count 0 (l.getLastD x₀)) then ctmcJumpPath hQ (3 * n) x₀ l else 0 := by
  set F : List (Fin n → Fin 3) → Bool := fun l => decide (G (count 0 (l.getLastD x₀)))
  have hlast : ∀ ω, (ctmcJumpPrefix x₀ ω (3 * n)).getLastD x₀ = ctmcJumpChain x₀ ω (3 * n) := by
    intro ω
    rw [ctmcJumpPrefix, List.getLastD_eq_getLast?, List.getLast?_map, List.getLast?_range]
    simp
  have hset : {ω | G (count 0 (ctmcJumpChain x₀ ω (3 * n)))} =
      (fun ω => F (ctmcJumpPrefix x₀ ω (3 * n))) ⁻¹' {true} := by
    ext ω
    simp only [F, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq, Set.mem_ofPred_eq,
      hlast]
  rw [hset, ← Measure.map_apply (measurable_comp_ctmcJumpPrefix x₀ _ F)
    (measurableSet_singleton _), map_ctmcInputMeasure_comp_ctmcJumpPrefix,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
  refine tsum_congr fun l => ?_
  simp only [F, eq_comm (a := true), decide_eq_true_eq]

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
