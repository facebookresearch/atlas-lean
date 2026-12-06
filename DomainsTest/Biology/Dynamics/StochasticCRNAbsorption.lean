/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.StochasticCRNAbsorption

/-!
# Tests for the Foster–Lyapunov absorption criterion

* The pure death network `A → ∅` with rate constant `1`: with the molecule count as level, every
  hypothesis of `hitProb_eq_one_of_drift` holds, so the chain started with `5` molecules reaches
  `0` with probability one, and its path is `0` from some time on.
* The pure birth network `A → 2 A`, whose generator for the count is `x ≥ 0`: no reaction lowers
  the count, and indeed the chain started with one molecule never reaches `0`, so the conclusion
  of the criterion fails there.
* The linear birth–death network `A → 2 A` at rate `2`, `A → ∅` at rate `1`: a death lowers the
  count at every nonempty state, but the generator of the count is `x > 0`, so the drift condition
  fails at every level, and the chain started with one molecule reaches `0` with probability at
  most `1/2`: the drift condition cannot be dropped.
-/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal
open MathlibExt.Biology.Dynamics.ComplexBalanced MathlibExt.Biology.Dynamics.SystemsBiology
  MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
  MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
  Domains.Biology.Dynamics.StochasticCRNAbsorption

/-! ### Pure death -/

-- The network `A → ∅` with one species and one reaction.
def deathNet : ReactionNetwork (Fin 1) (Fin 1) where
  src := fun _ _ => 1
  prod := fun _ _ => 0

theorem one_nonneg' : ∀ r : Fin 1, (0 : ℝ) ≤ (fun _ => 1) r := fun _ => zero_le_one

-- The stochastic mass-action chain of `A → ∅` with rate constant `1`.
noncomputable abbrev deathChain : StochasticCRN (Fin 1) (Fin 1) :=
  massAction deathNet (fun _ => 1) one_nonneg'

theorem deathChain_propensity (x : Fin 1 → ℕ) : deathChain.propensity 0 x = x 0 := by
  change propensity deathNet (fun _ => 1) 0 x = x 0
  simp [propensity, ReactionNetwork.propensity, deathNet]

theorem deathChain_jump (x : Fin 1 → ℕ) : deathChain.jump 0 x 0 = x 0 - 1 := by
  rw [jump_massAction]
  simp [fire, ReactionNetwork.fire, deathNet]

theorem finite_le (n : ℕ) : {x : Fin 1 → ℕ | x 0 ≤ n}.Finite := by
  refine (Fintype.piFinset fun _ : Fin 1 => Finset.range (n + 1)).finite_toSet.subset ?_
  intro x hx
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro s
  obtain rfl : s = 0 := Subsingleton.elim s 0
  have : x 0 ≤ n := hx
  rw [Finset.mem_range]
  omega

/-- From `5` molecules, the pure death chain reaches the empty state with probability one. -/
theorem deathChain_hitProb : hitProb deathChain.jumpPMF 0 ![5] = 1 := by
  refine hitProb_eq_one_of_drift deathChain (fun x => x 0) finite_le (fun x hx => ?_) (m := 0)
    (fun x _ => ?_) _
  · have hx0 : 1 ≤ x 0 := by
      by_contra h
      exact hx (funext fun s => by fin_cases s; simp; omega)
    refine ⟨0, ?_, ?_⟩
    · rw [deathChain_propensity]; exact_mod_cast hx0
    · rw [deathChain_jump]; omega
  · simp only [StochasticCRN.generator, Fin.sum_univ_one, deathChain_propensity, deathChain_jump]
    rcases Nat.eq_zero_or_pos (x 0) with h | h
    · simp [h]
    · rw [Nat.cast_sub h]
      push_cast
      nlinarith

/-- The empty state is absorbing, so the path from `5` molecules is `0` from some time on. -/
example : ∀ᵐ ω ∂deathChain.inputMeasure, ∃ t₀, ∀ t, t₀ ≤ t → deathChain.path ![5] ω t = 0 :=
  ae_exists_forall_path_eq deathChain
    (by simp [StochasticCRN.totalRate, deathChain_propensity]) deathChain_hitProb

/-! ### Pure birth -/

-- The network `A → 2 A`.
def birthNet : ReactionNetwork (Fin 1) (Fin 1) where
  src := fun _ _ => 1
  prod := fun _ _ => 2

-- The stochastic mass-action chain of `A → 2 A` with rate constant `1`.
noncomputable abbrev birthChain : StochasticCRN (Fin 1) (Fin 1) :=
  massAction birthNet (fun _ => 1) one_nonneg'

theorem birthChain_propensity (x : Fin 1 → ℕ) : birthChain.propensity 0 x = x 0 := by
  change propensity birthNet (fun _ => 1) 0 x = x 0
  simp [propensity, ReactionNetwork.propensity, birthNet]

/-- The generator of the count is `x ≥ 0`, and no reaction lowers the count. -/
example (x : Fin 1 → ℕ) : birthChain.generator (fun y => (y 0 : ℝ)) x = x 0 := by
  simp only [StochasticCRN.generator, Fin.sum_univ_one, birthChain_propensity, jump_massAction]
  simp [fire, ReactionNetwork.fire, birthNet]
  rcases Nat.eq_zero_or_pos (x 0) with h | h
  · simp [h]
  · rw [Nat.cast_sub h]
    push_cast
    ring

/-- Started with one molecule, the pure birth chain never reaches the empty state: every jump
adds a molecule. So the conclusion of `hitProb_eq_one_of_drift` fails without a reaction that
lowers the count. -/
example : hitProb birthChain.jumpPMF 0 ![1] = 0 := by
  have hsupp : ∀ y : Fin 1 → ℕ, 1 ≤ y 0 → ∀ z ∈ (birthChain.jumpPMF y).support, 1 ≤ z 0 := by
    intro y hy z hz
    have hT : birthChain.totalRate y ≠ 0 := by
      simp only [StochasticCRN.totalRate, Fin.sum_univ_one, birthChain_propensity]
      exact_mod_cast (by omega : y 0 ≠ 0)
    rw [StochasticCRN.jumpPMF, dite_eq_right hT, PMF.mem_support_map_iff] at hz
    obtain ⟨r, -, rfl⟩ := hz
    rw [jump_massAction]
    simp [fire, ReactionNetwork.fire, birthNet]
  simp only [hitProb]
  refine measure_mono_null (t := {ω | ¬ ∀ k y, (ω k).1 y ∈ (birthChain.jumpPMF y).support})
    (fun ω hω hall => ?_) (ae_iff.1 (JumpHold.ae_step_mem_support birthChain.jumpPMF))
  obtain ⟨n, hn⟩ := hω
  have hpos : ∀ n, 1 ≤ ctmcJumpChain ![1] ω n 0 := by
    intro n
    induction n with
    | zero => simp [ctmcJumpChain]
    | succ n ih => exact hsupp _ ih _ (hall n _)
  have := hpos n
  rw [hn] at this
  simp at this

/-! ### Linear birth and death: descent without drift -/

-- The network `A → 2 A`, `A → ∅`: reaction `0` is a birth, reaction `1` a death.
def bdNet : ReactionNetwork (Fin 1) (Fin 2) where
  src := fun _ _ => 1
  prod := fun r _ => if r = 0 then 2 else 0

-- Births at rate `2`, deaths at rate `1`.
noncomputable def bdRates : Fin 2 → ℝ := ![2, 1]

theorem bdRates_nonneg : ∀ r, 0 ≤ bdRates r := fun r => by fin_cases r <;> norm_num [bdRates]

-- The stochastic mass-action chain of the linear birth–death network.
noncomputable abbrev bdChain : StochasticCRN (Fin 1) (Fin 2) :=
  massAction bdNet bdRates bdRates_nonneg

theorem bdChain_propensity (r : Fin 2) (x : Fin 1 → ℕ) :
    bdChain.propensity r x = bdRates r * x 0 := by
  change propensity bdNet bdRates r x = _
  simp [propensity, ReactionNetwork.propensity, bdNet]

theorem bdChain_jump (r : Fin 2) (x : Fin 1 → ℕ) (hx : 1 ≤ x 0) :
    bdChain.jump r x = fun _ => if r = 0 then x 0 + 1 else x 0 - 1 := by
  rw [jump_massAction]
  funext s
  obtain rfl : s = 0 := Subsingleton.elim s 0
  fin_cases r
  · simp [fire, ReactionNetwork.fire, bdNet]
    omega
  · simp [fire, ReactionNetwork.fire, bdNet]

open scoped Classical in
-- The `M.jumpPMF x`-average of `h` at a state with positive total propensity, as a finite sum
-- over the reactions.
theorem tsum_jumpPMF_mul' {S ρ : Type*} [Fintype ρ] (M : StochasticCRN S ρ) {x : S → ℕ}
    (hx : M.totalRate x ≠ 0) (h : (S → ℕ) → ℝ≥0∞) :
    ∑' y, M.jumpPMF x y * h y =
      ∑ r, ENNReal.ofReal (M.propensity r x / M.totalRate x) * h (M.jump r x) := by
  rw [StochasticCRN.jumpPMF, dite_eq_right hx]
  simp only [PMF.map_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [tsum_eq_single (M.jump r x) fun y hy => by simp [hy]]
  simp [StochasticCRN.reactionPMF]

open scoped Classical in
-- The hitting probabilities of `o` are at most every `g` with `g o ≥ 1` and `∑_y K x y g y ≤ g x`
-- off `o`: by induction on the number of jumps, then by continuity from below.
theorem hitProb_le {σ : Type*} [MeasurableSpace σ] [Countable σ] [MeasurableSingletonClass σ]
    (K : σ → PMF σ) {o : σ} {g : σ → ℝ≥0∞} (hgo : 1 ≤ g o)
    (hsup : ∀ x, x ≠ o → ∑' y, K x y * g y ≤ g x) (x : σ) : hitProb K o x ≤ g x := by
  set A : σ → ℕ → Set (ℕ → (σ → σ) × ℝ) := fun y n => {ω | ∃ k ≤ n, ctmcJumpChain y ω k = o}
    with hAdef
  have hA : ∀ y n, MeasurableSet (A y n) := fun y n => by
    have : A y n = ⋃ k ∈ Finset.range (n + 1), (fun ω => ctmcJumpChain y ω k) ⁻¹' {o} := by
      ext ω
      simp [hAdef]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurable_jumpChain y k (measurableSet_singleton o)
  have hn : ∀ n y, JumpHold.inputMeasure K (A y n) ≤ g y := by
    intro n
    induction n with
    | zero =>
      intro y
      by_cases hy : y = o
      · exact prob_le_one.trans (hy ▸ hgo)
      · have : A y 0 = ∅ := by
          ext ω
          simp only [hAdef, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨k, hk, h⟩
          obtain rfl : k = 0 := by omega
          exact hy h
        rw [this, measure_empty]
        exact zero_le
    | succ n ih =>
      intro y
      by_cases hy : y = o
      · exact prob_le_one.trans (hy ▸ hgo)
      · have h := lintegral_comp_first K y (F := fun z => (A z n).indicator 1)
          fun z => measurable_one.indicator (hA z n)
        simp only [lintegral_indicator_one (hA _ _)] at h
        have hset : ∀ ω, ((A y (n + 1)).indicator 1 ω : ℝ≥0∞) =
            (A ((ω 0).1 y) n).indicator 1 (ctmcShift 1 ω) := fun ω => by
          simp only [Set.indicator, hAdef, Set.mem_ofPred_eq, Pi.one_apply]
          congr 1
          apply propext
          constructor
          · rintro ⟨k, hk, hk'⟩
            rcases k with _ | k
            · exact absurd hk' hy
            · exact ⟨k, by omega, by rw [← JumpHold.ctmcJumpChain_succ_eq]; exact hk'⟩
          · rintro ⟨k, hk, hk'⟩
            exact ⟨k + 1, by omega, by rw [JumpHold.ctmcJumpChain_succ_eq]; exact hk'⟩
        calc JumpHold.inputMeasure K (A y (n + 1))
            = ∫⁻ ω, (A ((ω 0).1 y) n).indicator 1 (ctmcShift 1 ω) ∂JumpHold.inputMeasure K := by
              rw [← lintegral_indicator_one (hA y (n + 1))]
              exact lintegral_congr hset
          _ = ∑' z, K y z * JumpHold.inputMeasure K (A z n) := h
          _ ≤ ∑' z, K y z * g z := tsum_le_tsum fun z => by gcongr; exact ih z
          _ ≤ g y := hsup y hy
  have hU : {ω : ℕ → (σ → σ) × ℝ | ∃ n, ctmcJumpChain x ω n = o} = ⋃ n, A x n := by
    ext ω
    simp only [hAdef, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, n, le_rfl, hn⟩
    · rintro ⟨n, k, -, hk⟩
      exact ⟨k, hk⟩
  have hmono : Monotone (A x) := fun m n hmn ω ⟨k, hk, h⟩ => ⟨k, hk.trans hmn, h⟩
  rw [hitProb, hU, hmono.measure_iUnion]
  exact iSup_le fun n => hn n x

/-- **The drift condition of `hitProb_eq_one_of_drift` is needed.** For the linear birth–death
chain with births at rate `2` and deaths at rate `1`, the count has finite sublevel sets and a
death lowers it at every nonempty state, but the generator of the count is `x > 0` at every state
`x ≥ 1`, so the drift condition fails at every level; and the chain started with one molecule
reaches the empty state with probability at most `1/2`, since `g(x) = (1/2)^x` solves its
first-step equations off `0` with `g(0) = 1`. -/
example : (∀ x : Fin 1 → ℕ, x ≠ 0 → ∃ r, 0 < bdChain.propensity r x ∧ bdChain.jump r x 0 < x 0) ∧
    (∀ x : Fin 1 → ℕ, x ≠ 0 → bdChain.generator (fun y => (y 0 : ℝ)) x = x 0) ∧
    hitProb bdChain.jumpPMF 0 ![1] ≤ ENNReal.ofReal (1 / 2) := by
  have hpos : ∀ x : Fin 1 → ℕ, x ≠ 0 → 1 ≤ x 0 := fun x hx => by
    by_contra h
    exact hx (funext fun s => by obtain rfl : s = 0 := Subsingleton.elim s 0; simp; omega)
  have htot : ∀ x : Fin 1 → ℕ, bdChain.totalRate x = 3 * x 0 := fun x => by
    simp only [StochasticCRN.totalRate, Fin.sum_univ_two, bdChain_propensity]
    norm_num [bdRates]
    ring
  refine ⟨fun x hx => ⟨1, ?_, ?_⟩, fun x hx => ?_, ?_⟩
  · rw [bdChain_propensity]
    have := hpos x hx
    norm_num [bdRates]
    omega
  · rw [bdChain_jump 1 x (hpos x hx)]
    have := hpos x hx
    simp
    omega
  · simp only [StochasticCRN.generator, Fin.sum_univ_two, bdChain_propensity,
      bdChain_jump _ x (hpos x hx)]
    have : ((x 0 - 1 : ℕ) : ℝ) = x 0 - 1 := by
      rw [Nat.cast_sub (hpos x hx), Nat.cast_one]
    norm_num [bdRates, this]
    ring
  · have h := hitProb_le bdChain.jumpPMF (o := 0)
      (g := fun y => ENNReal.ofReal ((1 / 2 : ℝ) ^ y 0)) (by simp) (fun x hx => ?_) ![1]
    · simpa using h
    have hx1 := hpos x hx
    have hT : bdChain.totalRate x ≠ 0 := by
      rw [htot]
      have : (1 : ℝ) ≤ x 0 := by exact_mod_cast hx1
      positivity
    rw [tsum_jumpPMF_mul' bdChain hT, Fin.sum_univ_two, bdChain_jump 0 x hx1,
      bdChain_jump 1 x hx1, htot, bdChain_propensity, bdChain_propensity]
    have h3 : (0 : ℝ) < 3 * x 0 := by
      have : (1 : ℝ) ≤ x 0 := by exact_mod_cast hx1
      positivity
    have e0 : bdRates 0 * x 0 / (3 * x 0) = 2 / 3 := by
      rw [div_eq_iff h3.ne']; norm_num [bdRates]; ring
    have e1 : bdRates 1 * x 0 / (3 * x 0) = 1 / 3 := by
      rw [div_eq_iff h3.ne']; norm_num [bdRates]; ring
    simp only [e0, e1, ite_true, show ¬ ((1 : Fin 2) = 0) from by decide, ite_false]
    obtain ⟨k, hk⟩ : ∃ k, x 0 = k + 1 := ⟨x 0 - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply le_of_eq
    congr 1
    ring

