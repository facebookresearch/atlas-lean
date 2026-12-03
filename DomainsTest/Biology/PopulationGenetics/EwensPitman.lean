/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.EwensPitman
public import Domains.Biology.PopulationGenetics.Ewens
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-! # Tests for the Ewens–Pitman urn on allelic partitions -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology

namespace DomainsTest.Biology.PopulationGenetics.EwensPitman

open Domains.Biology.PopulationGenetics.EwensPitman
open MathlibExt.Biology.PopulationGenetics.Ewens

/-- The partition `{1, 1}` of `2`. -/
def onesTwo : (2 : ℕ).Partition :=
  ⟨{1, 1}, fun hi ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton, or_self] at hi; omega, rfl⟩

/-- The partition `{2, 1}` of `3`. -/
def twoOne : (3 : ℕ).Partition :=
  ⟨{2, 1}, fun hi ↦ by simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hi; omega, rfl⟩

/-! ### The transition probabilities -/

-- The first element always starts a block, also for `θ = 0`, where `(θ + α K) / (θ + k)` would
-- be `0 / 0`.
example (α : ℝ) (π' : (1 : ℕ).Partition) : step α 0 (default : (0 : ℕ).Partition) π' = 1 := by
  rw [Subsingleton.elim π' (Nat.Partition.indiscrete 1)]
  simp [step]

-- From `{1}`, the second element starts a block with probability `(θ + α) / (θ + 1)` and joins
-- the block with probability `(1 - α) / (θ + 1)`.
example (α θ : ℝ) : step α θ (Nat.Partition.indiscrete 1) onesTwo = (θ + α) / (θ + 1) := by
  simp +decide [step, onesTwo]

example (α θ : ℝ) :
    step α θ (Nat.Partition.indiscrete 1) (Nat.Partition.indiscrete 2) = (1 - α) / (θ + 1) := by
  simp +decide [step]

-- From `{1, 1}`, joining either block gives `{2, 1}`: the weight counts both blocks.
example (α θ : ℝ) : step α θ onesTwo twoOne = 2 * (1 - α) / (θ + 2) := by
  simp +decide [step, onesTwo, twoOne]

-- From `{2, 1}`: a new block, growing the block of size `1`, and growing the block of size `2`.
example (α θ : ℝ) :
    step α θ twoOne ⟨{2, 1, 1}, fun hi ↦ by simp only [Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hi; omega, rfl⟩ =
      (θ + 2 * α) / (θ + 3) := by
  simp +decide [step, twoOne]
  ring

example (α θ : ℝ) :
    step α θ twoOne ⟨{2, 2}, fun hi ↦ by simp only [Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton, or_self] at hi; omega, rfl⟩ =
      (1 - α) / (θ + 3) := by
  simp +decide [step, twoOne]

example (α θ : ℝ) :
    step α θ twoOne ⟨{3, 1}, fun hi ↦ by simp only [Multiset.insert_eq_cons,
      Multiset.mem_cons, Multiset.mem_singleton] at hi; omega, rfl⟩ =
      (2 - α) / (θ + 3) := by
  simp +decide [step, twoOne]

-- For `α = 0` and `θ > 0` the urn is Hoppe's urn.
example {θ : ℝ} (hθ : 0 < θ) {k : ℕ} (π : k.Partition) (π' : (k + 1).Partition) :
    step 0 θ π π' = hoppeStep θ π π' := by
  unfold step hoppeStep
  congr 1
  · split_ifs with h₁ h₂
    · subst h₂
      simp [hθ.ne']
    · simp
    · rfl
  · refine sum_congr rfl fun j _ ↦ ?_
    split_ifs
    · ring
    · rfl

-- One step is a probability distribution.
example {α θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) (k : ℕ) (π : k.Partition) :
    IsProbabilityMeasure (stepKernel hα₀ hα₁ hθ k π) := inferInstance

/-! ### One-step conditional means

Bercu and Favaro build their martingales from the conditional means of `K_{n+1}` and
`K_{r,n+1}` given the partition after `n` draws: their (14) and (78). The step reproduces them. -/

private def addOne {k : ℕ} (π : k.Partition) : (k + 1).Partition :=
  ⟨1 ::ₘ π.parts, fun hi ↦ by
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · exact Nat.zero_lt_one
    · exact π.parts_pos hi,
    by simp [π.parts_sum, Nat.add_comm]⟩

private def grow {k : ℕ} (π : k.Partition) (j : ℕ) (hj : j ∈ π.parts) : (k + 1).Partition :=
  ⟨(j + 1) ::ₘ π.parts.erase j, fun hi ↦ by
    rcases Multiset.mem_cons.mp hi with rfl | hi
    · omega
    · exact π.parts_pos (Multiset.mem_of_mem_erase hi), by
    have hs := congrArg Multiset.sum (Multiset.cons_erase hj)
    simp only [Multiset.sum_cons, π.parts_sum] at hs ⊢
    omega⟩

/-- The mean of a function of the parts after one step from a partition `π` of `k ≥ 1`. -/
private lemma sum_step_mul {α θ : ℝ} {k : ℕ} (hk : k ≠ 0) (π : k.Partition)
    (g : Multiset ℕ → ℝ) :
    ∑ π' : (k + 1).Partition, step α θ π π' * g π'.parts =
      (θ + α * π.parts.card) / (θ + k) * g (1 ::ₘ π.parts) +
        ∑ j ∈ π.parts.toFinset, π.parts.count j * (j - α) / (θ + k) *
          g ((j + 1) ::ₘ π.parts.erase j) := by
  simp only [step, hk, ↓reduceIte, add_mul, sum_add_distrib, sum_mul]
  congr 1
  · rw [Finset.sum_eq_single (addOne π)]
    · simp [addOne]
    · intro b _ hb
      split_ifs with h
      · exact absurd (Nat.Partition.ext (by simpa [addOne] using h)) hb
      · exact zero_mul _
    · simp
  · rw [sum_comm]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single (grow π j (Multiset.mem_toFinset.mp hj))]
    · simp [grow]
    · intro b _ hb
      split_ifs with h
      · exact absurd (Nat.Partition.ext (by simpa [grow] using h)) hb
      · exact zero_mul _
    · simp

private lemma weights_sum {α θ : ℝ} (hα₁ : α < 1) (hθ : -α < θ) {k : ℕ} (hk : k ≠ 0)
    (π : k.Partition) :
    (θ + α * π.parts.card) / (θ + k) +
      ∑ j ∈ π.parts.toFinset, π.parts.count j * (j - α) / (θ + k) = 1 := by
  have h := sum_step_mul (α := α) (θ := θ) hk π (fun _ ↦ 1)
  simp only [mul_one] at h
  rw [← h, sum_step hα₁ hθ π]

-- (14): `E[K_{n+1} | F_n] = K_n + (θ + α K_n) / (θ + n)` for `n ≥ 1`.
example {α θ : ℝ} (hα₁ : α < 1) (hθ : -α < θ) {k : ℕ} (hk : k ≠ 0) (π : k.Partition) :
    ∑ π' : (k + 1).Partition, step α θ π π' * (π'.parts.card : ℝ) =
      π.parts.card + (θ + α * π.parts.card) / (θ + k) := by
  rw [sum_step_mul hk π (fun m ↦ (m.card : ℝ))]
  have hc : ∀ j ∈ π.parts.toFinset,
      π.parts.count j * (j - α) / (θ + k) * (((j + 1) ::ₘ π.parts.erase j).card : ℝ) =
        π.parts.count j * (j - α) / (θ + k) * π.parts.card := by
    intro j hj
    rw [Multiset.card_cons, Multiset.card_erase_add_one (Multiset.mem_toFinset.mp hj)]
  rw [sum_congr rfl hc, ← sum_mul, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
  have hw := weights_sum hα₁ hθ hk π
  linear_combination (π.parts.card : ℝ) * hw

-- (69) and (78): for `r ≥ 1`, `E[K_{r,n+1} | F_n] = (1 - (r - α) / (θ + n)) K_{r,n} + p_{r,n}`,
-- where `p_{r,n}` is the probability that draw `n + 1` creates a block of size `r`, as in
-- `centering`.
example {α θ : ℝ} (hα₁ : α < 1) (hθ : -α < θ) {k : ℕ} (hk : k ≠ 0) (π : k.Partition)
    {r : ℕ} (hr : 0 < r) :
    ∑ π' : (k + 1).Partition, step α θ π π' * (π'.parts.count r : ℝ) =
      (1 - (r - α) / (θ + k)) * π.parts.count r +
        (if r = 1 then (θ + α * π.parts.card) / (k + θ)
          else (r - 1 - α) * π.parts.count (r - 1) / (k + θ)) := by
  rw [sum_step_mul hk π (fun m ↦ (m.count r : ℝ))]
  have hθk : θ + k ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith
  set w : ℕ → ℝ := fun j ↦ π.parts.count j * (j - α) / (θ + k) with hw_def
  -- Growing a block of size `j` adds a block of size `j + 1` and removes one of size `j`.
  have hc : ∀ j ∈ π.parts.toFinset,
      w j * ((((j + 1) ::ₘ π.parts.erase j).count r : ℕ) : ℝ) =
        w j * π.parts.count r + ((if r - 1 = j then w j else 0) - (if r = j then w j else 0)) := by
    intro j hj
    have hjπ := Multiset.mem_toFinset.mp hj
    by_cases h₁ : r = j + 1
    · subst h₁
      have h₂ : j + 1 ≠ j := by omega
      rw [Multiset.count_cons_self, Multiset.count_erase_of_ne h₂]
      simp only [Nat.add_sub_cancel, ↓reduceIte, h₂, Nat.cast_add, Nat.cast_one]
      ring
    · have h₁' : r - 1 ≠ j := by omega
      by_cases h₂ : r = j
      · subst h₂
        have hpos : 1 ≤ π.parts.count r := Multiset.one_le_count_iff_mem.mpr hjπ
        rw [Multiset.count_cons_of_ne h₁, Multiset.count_erase_self, Nat.cast_sub hpos]
        simp only [h₁', ↓reduceIte, Nat.cast_one]
        ring
      · rw [Multiset.count_cons_of_ne h₁, Multiset.count_erase_of_ne h₂]
        simp [h₁', h₂]
  rw [sum_congr rfl hc, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_ite_eq, sum_ite_eq]
  have hw := weights_sum hα₁ hθ hk π
  -- A size that is no part carries no weight.
  have hmem : ∀ j, (if j ∈ π.parts.toFinset then w j else 0) = w j := by
    intro j
    split_ifs with h
    · rfl
    · simp [hw_def, Multiset.count_eq_zero.mpr (by simpa using h)]
  rw [hmem, hmem, Multiset.count_cons]
  simp only [hw_def] at hw ⊢
  rcases Nat.lt_or_ge r 2 with hr₂ | hr₂
  · obtain rfl : r = 1 := by omega
    have h0 : π.parts.count 0 = 0 := Multiset.count_eq_zero.mpr fun h ↦ (π.parts_pos h).ne' rfl
    simp only [↓reduceIte, Nat.sub_self, h0, Nat.cast_zero, zero_mul, zero_div, Nat.cast_one]
    push_cast
    rw [add_comm (k : ℝ) θ]
    linear_combination (π.parts.count 1 : ℝ) * hw
  · have hr1 : r ≠ 1 := by omega
    simp only [hr1, ↓reduceIte, add_zero, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [add_comm (k : ℝ) θ]
    linear_combination (π.parts.count r : ℝ) * hw

/-! ### The law of the path -/

instance (i : Finset.Iic 1) : Subsingleton (i : ℕ).Partition := by
  obtain ⟨n, hn⟩ := i
  have hn' : n ≤ 1 := Finset.mem_Iic.mp hn
  interval_cases n <;> infer_instance

private lemma eq_dirac_of_subsingleton {β : Type*} [MeasurableSpace β] [Subsingleton β]
    (μ : Measure β) [IsProbabilityMeasure μ] (b : β) : μ = Measure.dirac b := by
  ext s hs
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨y, hy⟩
  · simp
  · have : s = Set.univ := Set.eq_univ_of_forall fun z ↦ Subsingleton.elim y z ▸ hy
    subst this
    simp

-- After two draws the partition is `{1, 1}` with probability `(θ + α) / (θ + 1)`: the law
-- moves the path by `stepKernel`.
example {α θ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hθ : -α < θ) :
    law hα₀ hα₁ hθ {x | x 2 = onesTwo} = ENNReal.ofReal ((θ + α) / (θ + 1)) := by
  set κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, (i : ℕ).Partition) (n + 1).Partition :=
    fun k ↦ (stepKernel hα₀ hα₁ hθ k).comap (fun x ↦ x ⟨k, Finset.mem_Iic.2 le_rfl⟩)
      (measurable_pi_apply _) with hκ
  have hP : law hα₀ hα₁ hθ =
      Kernel.trajMeasure (X := fun n ↦ n.Partition) (Measure.dirac default) κ := rfl
  have hmap : (law hα₀ hα₁ hθ).map (fun x ↦ x 2) =
      κ 1 (fun i ↦ (default : (i : ℕ).Partition)) := by
    have h := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (μ₀ := (Measure.dirac default : Measure (0 : ℕ).Partition)) (κ := κ) (a := 1)
    have hsnd := congrArg Measure.snd h
    rw [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd (by fun_prop)] at hsnd
    have hfun : (Prod.snd ∘ fun x : (n : ℕ) → n.Partition ↦ (Preorder.frestrictLe 1 x, x (1 + 1)))
        = fun x ↦ x 2 := rfl
    rw [hfun] at hsnd
    rw [hP, ← hsnd,
      eq_dirac_of_subsingleton ((Kernel.trajMeasure _ κ).map (Preorder.frestrictLe 1))
        (fun i ↦ (default : (i : ℕ).Partition)),
      Measure.dirac_bind (Kernel.measurable _)]
  have hset : {x : (n : ℕ) → n.Partition | x 2 = onesTwo} = (fun x ↦ x 2) ⁻¹' {onesTwo} := rfl
  rw [hset, ← Measure.map_apply (measurable_pi_apply 2) (measurableSet_singleton _), hmap, hκ,
    Kernel.comap_apply, stepKernel_apply_singleton]
  congr 1
  change step α θ (default : (1 : ℕ).Partition) onesTwo = _
  rw [Subsingleton.elim (default : (1 : ℕ).Partition) (Nat.Partition.indiscrete 1)]
  simp +decide [step, onesTwo]

/-! ### The `α`-diversity and the block frequencies -/

-- A path with a single block for every `n ≥ 1` has `α`-diversity `0`.
example {α : ℝ} (hα : 0 < α) : diversity α Nat.Partition.indiscrete = 0 := by
  apply Tendsto.limUnder_eq
  have h : ∀ᶠ n : ℕ in atTop,
      ((Nat.Partition.indiscrete n).parts.card : ℝ) / (n : ℝ) ^ α = (n : ℝ) ^ (-α) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Nat.Partition.indiscrete_parts (by omega), Multiset.card_singleton, Nat.cast_one,
      Real.rpow_neg (Nat.cast_nonneg n), one_div]
  rw [tendsto_congr' h]
  exact (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

example (α : ℝ) : blockFreq α 1 = α := by
  simp [blockFreq]

example (α : ℝ) : blockFreq α 2 = α * (1 - α) / 2 := by
  simp [blockFreq, Nat.factorial]

-- `r p_α(r) = (r - 1 - α) p_α(r - 1)`: the recursion behind the limit (91) of Bercu and Favaro.
example (α : ℝ) (r : ℕ) (hr : 2 ≤ r) :
    r * blockFreq α r = (r - 1 - α) * blockFreq α (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  unfold blockFreq
  rw [show m + 2 - 1 = m + 1 by omega, Nat.add_sub_cancel, ascPochhammer_succ_eval,
    Nat.factorial_succ (m + 1)]
  push_cast
  have : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

-- The frequencies of sizes `1, …, m` add up to `1 - (1 - α)^{(m)} / m!`: they are the
-- probabilities of Sibuya's distribution, whose tail `(1 - α)^{(m)} / m!` tends to zero.
example (α : ℝ) (m : ℕ) :
    ∑ r ∈ Finset.Icc 1 m, blockFreq α r =
      1 - (ascPochhammer ℝ m).eval (1 - α) / m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, blockFreq, Nat.add_sub_cancel,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-! ### The centering of `K_{r,n}` -/

-- Before the second draw the centering is zero.
example (α θ : ℝ) (r : ℕ) (x : (n : ℕ) → n.Partition) : centering α θ r x 1 = 0 := by
  simp [centering]

-- For blocks of size one, after two draws the centering is the probability `(θ + α) / (θ + 1)`
-- that the second element starts a new block.
example {α θ : ℝ} (hα₁ : α < 1) (hθ : -α < θ) (x : (n : ℕ) → n.Partition)
    (hx : x 1 = Nat.Partition.indiscrete 1) :
    centering α θ 1 x 2 = (θ + α) / (1 + θ) := by
  have h₁ : (1 : ℝ) + θ ≠ 0 := by linarith
  have h₂ : θ + α ≠ 0 := by linarith
  simp only [centering, Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.prod_singleton,
    ite_true, hx, Nat.Partition.indiscrete_parts one_ne_zero, Multiset.card_singleton]
  push_cast
  rw [sub_self, zero_add, mul_one]
  field_simp

-- From `n ≥ r` on, the centering follows the recursion of the conditional mean of `K_{r,n+1}`:
-- `c_{n+1} = (1 - (r - α) / (θ + n)) c_n + p_{r,n}`, which with (78) makes
-- `b_{r,n} (K_{r,n} - c_n)` a martingale.
example {α θ : ℝ} (hα₁ : α < 1) (hθ : -α < θ) (r : ℕ) (hr : 0 < r)
    (x : (n : ℕ) → n.Partition) (n : ℕ) (hn : r ≤ n) :
    centering α θ r x (n + 1) = (1 - (r - α) / (θ + n)) * centering α θ r x n +
      (if r = 1 then (θ + α * (x n).parts.card) / (n + θ)
        else (r - 1 - α) * (x n).parts.count (r - 1) / (n + θ)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (r : ℝ) ≤ n := by exact_mod_cast hn
  have hb : ∏ k ∈ Finset.Ico r n, ((k : ℝ) + θ) / ((k : ℝ) - r + θ + α) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    have hk' : (r : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
    exact div_ne_zero (by linarith) (by linarith)
  have h₁ : (n : ℝ) + θ ≠ 0 := by linarith
  have h₁' : θ + (n : ℝ) ≠ 0 := by linarith
  have h₂ : (n : ℝ) - r + θ + α ≠ 0 := by linarith
  have key : ∀ S B P : ℝ, B ≠ 0 →
      (S + B * (((n : ℝ) + θ) / ((n : ℝ) - r + θ + α)) * P) /
          (B * (((n : ℝ) + θ) / ((n : ℝ) - r + θ + α))) =
        (1 - (r - α) / (θ + n)) * (S / B) + P := by
    intro S B P hB
    field_simp
    ring
  simp only [centering]
  rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n), Finset.prod_Ico_succ_top hn]
  exact key _ _ _ hb

end DomainsTest.Biology.PopulationGenetics.EwensPitman
