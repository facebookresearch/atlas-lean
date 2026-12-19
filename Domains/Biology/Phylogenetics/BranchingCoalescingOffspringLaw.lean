/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Probability.Moments.IntegrableExpMul
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Color offspring in the branching–coalescing network

The founding color starts with one lineage. Its size jumps up at rate `j` and down at
rate `j * (α + μ + (j - 1) * β)`, with rate `j * μ` of marked downward jumps. A mark
creates one child color. Holding times do not affect the number of marks.

We sum the weights of finite first-passage histories of this embedded jump chain. At
level `k + 1`, a downward jump ends the history; an upward jump is followed by a history
from `k + 2` back to `k + 1` and an independent history from `k + 1` to `k`. This first-step
decomposition, rather than a prescribed generating function, defines the offspring law.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Topology ENNReal

namespace Phylogenetics.BranchingCoalescing

/-- Positive death, pair-coalescence and mutation parameters `α`, `β`, `μ`. The split rate is
one per lineage; the merge rate is `2β` per unordered pair of the same color.

Sources: Bienvenu and Duchamps, *A branching process with coalescence to model random
phylogenetic networks*, arXiv:2211.02407v2, §1.2. -/
structure Rates where
  /-- Positive death rate per lineage.
Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2. -/
  death : ℝ
  /-- Positive half-rate of merging per unordered same-color pair.
Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2. -/
  coal : ℝ
  /-- Positive rate of mutation to a previously unseen color, per lineage.
Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2. -/
  mutation : ℝ
  /-- The death rate is strictly positive.
Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2. -/
  death_pos : 0 < death
  /-- The same-color pair coalescence parameter is strictly positive.
Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2. -/
  coal_pos : 0 < coal
  /-- The mutation rate is strictly positive.
Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2. -/
  mutation_pos : 0 < mutation

namespace Rates

private def rho (r : Rates) (k : ℕ) : ℝ := r.death + r.mutation + k * r.coal

private theorem rho_pos (r : Rates) (k : ℕ) : 0 < r.rho k := by
  unfold rho
  linarith [r.death_pos, r.mutation_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) r.coal_pos.le]

-- A finite first passage from j to j-1. The Boolean marks a mutation on a down-step.
private inductive Excursion where
  | down (mark : Bool)
  | up (above resumed : Excursion)
  deriving DecidableEq

private def decode : Bool ⊕ Excursion × Excursion ≃ Excursion where
  toFun := Sum.elim Excursion.down (fun t => .up t.1 t.2)
  invFun | .down b => .inl b | .up x y => .inr (x, y)
  left_inv := by rintro (b | ⟨x, y⟩) <;> rfl
  right_inv := by intro t; cases t <;> rfl

private def height : Excursion → ℕ
  | .down _ => 1
  | .up x y => max (height x) (height y) + 1

private def marks : Excursion → ℕ
  | .down b => if b then 1 else 0
  | .up x y => marks x + marks y

private def levels : ℕ → Finset Excursion
  | 0 => ∅
  | n + 1 => ((univ : Finset Bool).disjSum (levels n ×ˢ levels n)).map decode.toEmbedding

private theorem mem_levels (t : Excursion) (n : ℕ) : t ∈ levels n ↔ height t ≤ n := by
  induction n generalizing t with
  | zero => cases t <;> simp [levels, height]
  | succ n ih =>
    rw [levels, mem_map_equiv]
    cases t with
    | down b => change Sum.inl b ∈ _ ↔ 1 ≤ n + 1; simp
    | up x y => change Sum.inr (x, y) ∈ _ ↔ max (height x) (height y) + 1 ≤ n + 1; simp [ih]

private theorem levels_tendsto : Tendsto levels atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup height)] with n hn
  intro t ht
  exact (mem_levels t n).2 ((le_sup ht).trans hn)

private theorem sum_succ (f : Excursion → ℝ) (d : ℕ) :
    ∑ t ∈ levels (d + 1), f t = f (.down true) + f (.down false) +
      ∑ x ∈ levels d, ∑ y ∈ levels d, f (.up x y) := by
  simp only [levels, sum_map, sum_disjSum, sum_product, Fintype.sum_bool, decode,
    Equiv.coe_fn_mk, Equiv.toEmbedding_apply, Sum.elim_inl, Sum.elim_inr]

private def weight (r : Rates) : Excursion → ℕ → ℝ
  | .down b, k => (if b then r.mutation else r.death + k * r.coal) / (1 + r.rho k)
  | .up x y, k => weight r x (k + 1) * weight r y k / (1 + r.rho k)

private theorem weight_nonneg (r : Rates) (t : Excursion) (k : ℕ) : 0 ≤ r.weight t k := by
  induction t generalizing k with
  | down b =>
    have := r.death_pos
    have := r.coal_pos
    have := r.mutation_pos
    have := r.rho_pos k
    cases b <;> simp only [weight, Bool.false_eq_true, ite_false, ite_true] <;> positivity
  | up x y ihx ihy => exact div_nonneg (mul_nonneg (ihx _) (ihy _)) (by linarith [r.rho_pos k])

private def gfTerm (r : Rates) (k : ℕ) (z : ℝ) (t : Excursion) : ℝ := r.weight t k * z ^ marks t

private def partialG (r : Rates) (d k : ℕ) (z : ℝ) : ℝ := ∑ t ∈ levels d, r.gfTerm k z t

private theorem partialG_nonneg (r : Rates) (d k : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ r.partialG d k z :=
  sum_nonneg fun t _ => mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz _)

private theorem partialG_step (r : Rates) (d k : ℕ) (z : ℝ) :
    r.partialG (d + 1) k z = (r.death + k * r.coal + r.mutation * z +
      r.partialG d (k + 1) z * r.partialG d k z) / (1 + r.rho k) := by
  unfold partialG
  rw [sum_succ]
  simp only [gfTerm, weight, marks, Bool.false_eq_true, ite_false, ite_true, pow_one, pow_zero,
    mul_one, pow_add]
  simp_rw [show ∀ a b c d e : ℝ, a * b / e * (c * d) = (a * c) * (b * d) / e by
    intros; ring, ← sum_div, ← mul_sum, ← sum_mul]
  ring

private theorem partialG_le_one (r : Rates) (d k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    r.partialG d k z ≤ 1 := by
  induction d generalizing k with
  | zero => simp [partialG, levels]
  | succ d ih =>
    rw [partialG_step, div_le_iff₀ (by linarith [r.rho_pos k])]
    have hp := mul_le_mul (ih (k + 1)) (ih k) (r.partialG_nonneg d k hz.1) (by norm_num)
    unfold rho
    linarith [mul_le_mul_of_nonneg_left hz.2 r.mutation_pos.le]

private def gen (r : Rates) (k : ℕ) (z : ℝ) : ℝ := ∑' t, r.gfTerm k z t

private theorem gfTerm_summable (r : Rates) (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Summable (r.gfTerm k z) := by
  have hn : ∀ t, 0 ≤ r.gfTerm k z t := fun t =>
    mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz.1 _)
  apply summable_of_sum_le hn (c := 1)
  intro s
  calc
    _ ≤ r.partialG (s.sup height) k z := sum_le_sum_of_subset_of_nonneg
      (fun t ht => (mem_levels _ _).2 (le_sup ht)) (fun t _ _ => hn t)
    _ ≤ 1 := r.partialG_le_one _ _ hz

private theorem gen_limit (r : Rates) (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun d => r.partialG d k z) atTop (𝓝 (r.gen k z)) :=
  (r.gfTerm_summable k hz).hasSum.comp levels_tendsto

private theorem gen_mem (r : Rates) (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    r.gen k z ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (r.gen_limit k hz) (Eventually.of_forall fun d =>
    ⟨r.partialG_nonneg d k hz.1, r.partialG_le_one d k hz⟩)

private theorem gen_step_of_sum (r : Rates) (k : ℕ) {z : ℝ} (hs : Summable (r.gfTerm k z))
    (ht : Summable (r.gfTerm (k + 1) z)) :
    r.gen k z * (1 + r.rho k - r.gen (k + 1) z) = r.death + k * r.coal + r.mutation * z := by
  have h₀ : Tendsto (fun d => r.partialG d k z) atTop (𝓝 (r.gen k z)) :=
    hs.hasSum.comp levels_tendsto
  have h₁ : Tendsto (fun d => r.partialG d (k + 1) z) atTop (𝓝 (r.gen (k + 1) z)) :=
    ht.hasSum.comp levels_tendsto
  have h := h₀.comp (tendsto_add_atTop_nat 1)
  have h' := (tendsto_const_nhds (x := r.death + k * r.coal + r.mutation * z)).add
    (h₁.mul h₀)
  have he : r.gen k z = _ := tendsto_nhds_unique h
    ((h'.div_const (1 + r.rho k)).congr (fun d => (r.partialG_step d k z).symm))
  have he' := (eq_div_iff (by linarith [r.rho_pos k] : 1 + r.rho k ≠ 0)).mp he
  linarith only [he']

private theorem gen_step (r : Rates) (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    r.gen k z * (1 + r.rho k - r.gen (k + 1) z) = r.death + k * r.coal + r.mutation * z :=
  r.gen_step_of_sum k (r.gfTerm_summable k hz) (r.gfTerm_summable (k + 1) hz)

private def ratioProd (r : Rates) (k n : ℕ) : ℝ := ∏ i ∈ range n, (r.rho (k + i))⁻¹

private theorem prod_nonneg (r : Rates) (k n : ℕ) : 0 ≤ r.ratioProd k n :=
  Finset.prod_nonneg fun i _ => (inv_pos.mpr (r.rho_pos (k + i))).le

private theorem prod_summable (r : Rates) (k : ℕ) : Summable (r.ratioProd k) := by
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge (2 / r.coal)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hρ : 2 ≤ r.rho (k + n) := by
    have h := (div_le_iff₀ r.coal_pos).mp (hN.trans (Nat.cast_le.mpr hn))
    simp only [rho, Nat.cast_add, add_mul]
    linarith [r.death_pos, r.mutation_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) r.coal_pos.le]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (r.prod_nonneg _ _),
    abs_of_nonneg (r.prod_nonneg _ _)]
  unfold ratioProd
  rw [prod_range_succ, mul_comm (1 / 2)]
  exact mul_le_mul_of_nonneg_left (by rw [one_div]; exact inv_anti₀ (by norm_num) hρ)
    (r.prod_nonneg _ _)

private theorem prod_shift (r : Rates) (k n : ℕ) :
    r.ratioProd k (n + 1) = (r.rho k)⁻¹ * r.ratioProd (k + 1) n := by
  simp only [ratioProd, prod_range_succ', Nat.add_zero]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show k + (i + 1) = k + 1 + i by omega]

private theorem gen_one (r : Rates) (k : ℕ) : r.gen k 1 = 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hb (n k : ℕ) : 1 - r.gen k 1 ≤ r.ratioProd k n := by
    induction n generalizing k with
    | zero => simpa [ratioProd] using sub_le_self (1 : ℝ) (r.gen_mem k h1).1
    | succ n ih =>
      rw [prod_shift, ← div_eq_inv_mul, le_div_iff₀ (r.rho_pos k)]
      have he := r.gen_step k h1
      have hρ : r.death + k * r.coal + r.mutation * 1 = r.rho k := by unfold rho; ring
      rw [hρ] at he
      nlinarith [ih (k + 1), mul_nonneg (sub_nonneg.mpr (r.gen_mem k h1).2)
        (sub_nonneg.mpr (r.gen_mem (k + 1) h1).2)]
  have hle : 1 - r.gen k 1 ≤ 0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds (r.prod_summable k).tendsto_atTop_zero (fun n => hb n k)
  linarith [(r.gen_mem k h1).2]

private def historyLaw (r : Rates) (k : ℕ) : PMF Excursion := by
  refine ⟨fun t => ENNReal.ofReal (r.weight t k), ?_⟩
  have hh (t : Excursion) : r.gfTerm k 1 t = r.weight t k := by simp [gfTerm]
  have hs := (r.gfTerm_summable k (z := 1) ⟨zero_le_one, le_rfl⟩).congr hh
  apply CompleteLattice.summable.hasSum_iff.2
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => r.weight_nonneg t k) hs]
  simpa only [gen, hh, ENNReal.ofReal_one] using congrArg ENNReal.ofReal (r.gen_one k)

/-- With positive rates `α, β, μ`, the distribution of the number of mutations before the
embedded lineage chain first goes from `k + 1` to `k`. Each upward step at level `j` starts
an excursion at `j + 1` before resuming at `j`; a downward step is marked with probability
`μ / (α + μ + (j - 1)β)`. At `k = 0` the count is the offspring of one color.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §2.2, proof of Theorem 2.5. -/
@[no_expose] def offspring (r : Rates) (k : ℕ) : PMF ℕ := (r.historyLaw k).map marks

open MeasureTheory MathlibExt.Probability

private theorem pgf_eq_gen_of_integrable (r : Rates) (k : ℕ) {z : ℝ}
    (hi₀ : Integrable (fun n : ℕ => z ^ n) (r.offspring k).toMeasure) :
    pgf id (r.offspring k).toMeasure z = r.gen k z := by
  let _ : MeasurableSpace Excursion := ⊤
  have hm : Measurable marks := fun _ _ => MeasurableSet.of_discrete
  rw [offspring, ← PMF.toMeasure_map _ _ hm] at hi₀
  have hi : Integrable (fun t => z ^ marks t) (r.historyLaw k).toMeasure := hi₀.comp_measurable hm
  rw [pgf_def, offspring, ← PMF.toMeasure_map _ _ hm,
    integral_map hm.aemeasurable (measurable_from_nat.aestronglyMeasurable)]
  simp only [id_eq]
  rw [(r.historyLaw k).integral_eq_tsum _ hi]
  apply tsum_congr
  intro t
  change (ENNReal.ofReal (r.weight t k)).toReal * z ^ marks t = r.weight t k * z ^ marks t
  rw [ENNReal.toReal_ofReal (r.weight_nonneg t k)]

private theorem pgf_eq_gen (r : Rates) (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (r.offspring k).toMeasure z = r.gen k z :=
  r.pgf_eq_gen_of_integrable k (integrable_pow_of_abs_le_one measurable_id
    (show |z| ≤ 1 by simpa only [abs_of_nonneg hz.1] using hz.2))

/-- Finite continued fraction for positive rates `α, β, μ` and `0 ≤ z ≤ 1`. Starting at
level `k + 1`, the depth-zero tail is zero. Each additional level replaces its deeper
tail `u` with `(α + kβ + μz) / (1 + α + μ + kβ - u)`.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5. -/
def convergent (r : Rates) (z : unitInterval) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => (r.death + k * r.coal + r.mutation * z) /
      (1 + (r.death + r.mutation + k * r.coal) - convergent r z n (k + 1))

private theorem convergent_error (r : Rates) (z : unitInterval) (n k : ℕ) :
    r.gen k z - r.convergent z n k ∈ Set.Icc 0 (r.ratioProd k n) := by
  induction n generalizing k with
  | zero => simpa [convergent, ratioProd] using r.gen_mem k z.2
  | succ n ih =>
    obtain ⟨hlo, hhi⟩ := ih (k + 1)
    have hg := r.gen_mem k z.2
    have hg' := r.gen_mem (k + 1) z.2
    have hD : r.rho k ≤ 1 + r.rho k - r.convergent z n (k + 1) := by linarith [hg'.2]
    have hp := (r.rho_pos k).trans_le hD
    have hd : r.gen k z - r.convergent z (n + 1) k =
        r.gen k z * (r.gen (k + 1) z - r.convergent z n (k + 1)) /
          (1 + r.rho k - r.convergent z n (k + 1)) := by
      rw [convergent]
      rw [← rho]
      field_simp [hp.ne']
      linarith only [r.gen_step k z.2]
    rw [hd, prod_shift, ← div_eq_inv_mul]
    refine ⟨div_nonneg (mul_nonneg hg.1 hlo) hp.le, ?_⟩
    apply div_le_div₀ (r.prod_nonneg _ _) _ (r.rho_pos k) hD
    simpa only [one_mul] using mul_le_mul hg.2 hhi hlo zero_le_one

/-- For positive rates `α, β, μ`, any starting level `k + 1`, and `z ∈ [0,1]`, the
finite continued fractions with zero terminal tail converge to the probability generating
function of the number of mutations before the chain first reaches `k`. Taking `k = 0`
gives the offspring generating function of the founding color. This convergence statement is on
the real interval `[0,1]`; `offspring_pgf_pole` continues the power series, not its approximants.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5, continued fraction on `[0,1]`.
-/
theorem tendsto_convergent_pgf (r : Rates) (z : unitInterval) (k : ℕ) :
    Tendsto (fun n => r.convergent z n k) atTop (𝓝 (pgf id (r.offspring k).toMeasure z)) := by
  rw [r.pgf_eq_gen k z.2]
  have h0 : Tendsto (fun n => r.gen k z - r.convergent z n k) atTop (𝓝 0) :=
    squeeze_zero (fun n => (r.convergent_error z n k).1)
      (fun n => (r.convergent_error z n k).2) (r.prod_summable k).tendsto_atTop_zero
  simpa using (tendsto_const_nhds (x := r.gen k z)).sub h0

private def cap (r : Rates) (k : ℕ) : ℝ := r.mutation * ∑' n, r.ratioProd k (n + 1)

private theorem cap_nonneg (r : Rates) (k : ℕ) : 0 ≤ r.cap k :=
  mul_nonneg r.mutation_pos.le (tsum_nonneg fun _ => r.prod_nonneg _ _)

private theorem cap_bound (r : Rates) (k : ℕ) : r.cap k ≤ r.cap 0 := by
  apply mul_le_mul_of_nonneg_left _ r.mutation_pos.le
  apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 1).2 (r.prod_summable k))
    ((summable_nat_add_iff 1).2 (r.prod_summable 0))
  intro n
  apply Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (r.rho_pos (k + i))).le)
  intro i _
  apply inv_anti₀ (r.rho_pos _)
  simp only [rho, zero_add, Nat.cast_add, add_mul]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) r.coal_pos.le]

private theorem cap_step (r : Rates) (k : ℕ) : r.rho k * r.cap k = r.mutation + r.cap (k + 1) := by
  unfold cap
  simp_rw [r.prod_shift k, tsum_mul_left]
  rw [(r.prod_summable (k + 1)).tsum_eq_zero_add]
  simp only [ratioProd, range_zero, prod_empty]
  field_simp [(r.rho_pos k).ne']

private def markTerm (r : Rates) (k : ℕ) (t : Excursion) : ℝ := r.weight t k * marks t

private def partialM (r : Rates) (d k : ℕ) : ℝ := ∑ t ∈ levels d, r.markTerm k t

private theorem massSum (r : Rates) (d k : ℕ) :
    ∑ t ∈ levels d, r.weight t k = r.partialG d k 1 := by simp [partialG, gfTerm]

private theorem partialM_step (r : Rates) (d k : ℕ) :
    r.partialM (d + 1) k = (r.mutation + r.partialM d (k + 1) * r.partialG d k 1 +
      r.partialG d (k + 1) 1 * r.partialM d k) / (1 + r.rho k) := by
  rw [partialM, sum_succ]
  simp only [markTerm, weight, marks, Bool.false_eq_true, ite_true, ite_false, Nat.cast_one,
    Nat.cast_zero, mul_zero, mul_one, add_zero, Nat.cast_add]
  simp_rw [show ∀ a b c d e : ℝ, a * b / e * (c + d) = ((a * c) * b + a * (b * d)) / e by
    intros; ring, ← sum_div, sum_add_distrib, ← mul_sum, ← sum_mul]
  simp only [massSum, partialM, markTerm]
  ring

private theorem partialM_bound (r : Rates) (d k : ℕ) : r.partialM d k ≤ r.cap k := by
  induction d generalizing k with
  | zero => simpa [partialM, levels] using r.cap_nonneg k
  | succ d ih =>
    rw [partialM_step, div_le_iff₀ (by linarith [r.rho_pos k])]
    have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
    have hA := mul_le_mul (ih (k + 1)) (r.partialG_le_one d k h1)
      (r.partialG_nonneg d k zero_le_one) (r.cap_nonneg _)
    have hB := mul_le_mul (r.partialG_le_one d (k + 1) h1) (ih k)
      (show 0 ≤ r.partialM d k from sum_nonneg fun t _ =>
        mul_nonneg (r.weight_nonneg t k) (Nat.cast_nonneg _)) zero_le_one
    linarith only [hA, hB, r.cap_step k]

private def meanMarks (r : Rates) (k : ℕ) : ℝ := ∑' t, r.markTerm k t

private theorem mark_nonneg (r : Rates) (k : ℕ) (t : Excursion) : 0 ≤ r.markTerm k t :=
  mul_nonneg (r.weight_nonneg t k) (Nat.cast_nonneg _)

private theorem mark_summable (r : Rates) (k : ℕ) : Summable (r.markTerm k) := by
  apply summable_of_sum_le (r.mark_nonneg k) (c := r.cap k)
  intro s
  calc
    _ ≤ r.partialM (s.sup height) k := sum_le_sum_of_subset_of_nonneg
      (fun t ht => (mem_levels _ _).2 (le_sup ht)) (fun t _ _ => r.mark_nonneg k t)
    _ ≤ r.cap k := r.partialM_bound _ _

private theorem mean_limit (r : Rates) (k : ℕ) :
    Tendsto (fun d => r.partialM d k) atTop (𝓝 (r.meanMarks k)) :=
  (r.mark_summable k).hasSum.comp levels_tendsto

private theorem mean_step (r : Rates) (k : ℕ) :
    r.rho k * r.meanMarks k = r.mutation + r.meanMarks (k + 1) := by
  have hg (j : ℕ) : Tendsto (fun d => r.partialG d j 1) atTop (𝓝 1) :=
    by simpa only [r.gen_one] using r.gen_limit j (z := 1) ⟨zero_le_one, le_rfl⟩
  have h := ((tendsto_const_nhds (x := r.mutation)).add ((r.mean_limit (k + 1)).mul (hg k))).add
    ((hg (k + 1)).mul (r.mean_limit k))
  have he := tendsto_nhds_unique ((r.mean_limit k).comp (tendsto_add_atTop_nat 1))
    ((h.div_const (1 + r.rho k)).congr (fun d => (r.partialM_step d k).symm))
  have he' := (eq_div_iff (by linarith [r.rho_pos k] : 1 + r.rho k ≠ 0)).mp he
  linarith only [he']

private theorem mean_eq_cap (r : Rates) (k : ℕ) : r.meanMarks k = r.cap k := by
  have hb (j : ℕ) : r.meanMarks j ≤ r.cap j := le_of_tendsto' (r.mean_limit j) fun d =>
    r.partialM_bound d j
  have hd (n j : ℕ) : r.cap j - r.meanMarks j ≤ r.ratioProd j n * r.cap 0 := by
    induction n generalizing j with
    | zero =>
      simp only [ratioProd, range_zero, prod_empty, one_mul]
      linarith [r.cap_bound j, show 0 ≤ r.meanMarks j from tsum_nonneg (r.mark_nonneg j)]
    | succ n ih =>
      rw [prod_shift, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (r.rho_pos j)]
      linarith only [r.mean_step j, r.cap_step j, ih (j + 1)]
  have ht := ((r.prod_summable k).tendsto_atTop_zero.mul_const (r.cap 0))
  have hu := ge_of_tendsto' ht (fun n => hd n k)
  simpa using le_antisymm (hb k) (by linarith : r.cap k ≤ r.meanMarks k)

private theorem lintegral_offspring (r : Rates) (k : ℕ) (f : ℕ → ℝ≥0∞) :
    ∫⁻ n, f n ∂(r.offspring k).toMeasure =
      ∑' t, f (marks t) * ENNReal.ofReal (r.weight t k) := by
  classical
  rw [lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), offspring, PMF.map_apply,
    ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
  rw [tsum_comm]
  apply tsum_congr
  intro t
  simp only [tsum_ite_eq, historyLaw]
  rfl

/-- For positive death, coalescence and mutation parameters `α, β, μ`, the expected number
of mutations of the founding color is `μ` times the sum for `j ≥ 1` of the products
of `1 / (α + μ + iβ)` over `0 ≤ i < j`. The sum converges to a finite real number.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5, mean formula. -/
theorem mean_offspring (r : Rates) :
    Summable (fun n : ℕ => ∏ i ∈ range (n + 1), (r.death + r.mutation + i * r.coal)⁻¹) ∧
      GaltonWatson.mean (r.offspring 0).toMeasure = ENNReal.ofReal
        (r.mutation * ∑' n : ℕ, ∏ i ∈ range (n + 1), (r.death + r.mutation + i * r.coal)⁻¹) := by
  refine ⟨?_, ?_⟩
  · simpa only [ratioProd, rho, Nat.zero_add] using (summable_nat_add_iff 1).2 (r.prod_summable 0)
  · rw [GaltonWatson.mean, lintegral_offspring]
    have he := ENNReal.ofReal_tsum_of_nonneg (r.mark_nonneg 0) (r.mark_summable 0)
    have hc := r.mean_eq_cap 0
    change (∑' t, (marks t : ℝ≥0∞) * ENNReal.ofReal (r.weight t 0)) = _
    calc
      _ = ∑' t, ENNReal.ofReal (r.markTerm 0 t) := tsum_congr fun t => by
        simp [markTerm, mul_comm]
      _ = ENNReal.ofReal (r.meanMarks 0) := he.symm
      _ = _ := by rw [hc]; simp [cap, ratioProd, rho]

private theorem zero_support (r : Rates) : 0 ∈ (r.offspring 0).support := by
  apply (PMF.mem_support_map_iff ..).2
  refine ⟨Excursion.down false, ?_, rfl⟩
  apply (PMF.mem_support_iff _ _).2
  change ENNReal.ofReal (r.weight (.down false) 0) ≠ 0
  apply ENNReal.ofReal_ne_zero_iff.mpr
  simpa only [weight, Bool.false_eq_true, ite_false, Nat.cast_zero, zero_mul, add_zero] using
    div_pos r.death_pos (show 0 < 1 + r.rho 0 by linarith [r.rho_pos 0])

/-- For positive `α, β, μ`, the color tree started with one color becomes extinct almost surely
if and only if `μ ∑_{j≥1} ∏_{0≤i<j} (α + μ + iβ)⁻¹ ≤ 1`. Equality is included.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2 and Theorem 2.5. -/
theorem extinction_iff (r : Rates) : GaltonWatson.extinctionProb (r.offspring 0).toMeasure = 1 ↔
    r.mutation * ∑' n : ℕ, ∏ i ∈ range (n + 1), (r.death + r.mutation + i * r.coal)⁻¹ ≤ 1 := by
  have hne : (r.offspring 0).toMeasure {1} ≠ 1 := by
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
    intro h
    have hs := (PMF.apply_eq_one_iff _ _).1 h
    have hz := r.zero_support
    simp [hs] at hz
  rw [GaltonWatson.extinctionProb_eq_one_iff _ hne, r.mean_offspring.2]
  rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one]

private theorem pow_integrable_of_bound (r : Rates) (k : ℕ) {z U : ℝ} (hz : 0 ≤ z)
    (hU : ∀ d, r.partialG d k z ≤ U) :
    Integrable (fun n : ℕ => z ^ n) (r.offspring k).toMeasure := by
  have hn (t : Excursion) : 0 ≤ r.gfTerm k z t := mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz _)
  have hs : Summable (r.gfTerm k z) := summable_of_sum_le hn (c := U) fun s => by
    calc
      _ ≤ r.partialG (s.sup height) k z := sum_le_sum_of_subset_of_nonneg
        (fun t ht => (mem_levels _ _).2 (le_sup ht)) (fun t _ _ => hn t)
      _ ≤ U := hU _
  refine ⟨measurable_from_nat.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ (fun n : ℕ => pow_nonneg hz n))).2 ?_⟩
  rw [r.lintegral_offspring]
  have hw (t : Excursion) : ENNReal.ofReal (z ^ marks t) * ENNReal.ofReal (r.weight t k) =
      ENNReal.ofReal (r.gfTerm k z t) := by
    rw [gfTerm, ENNReal.ofReal_mul (r.weight_nonneg t k), mul_comm]
  simp_rw [hw]
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs]
  exact ENNReal.ofReal_lt_top

/-- For positive `α, β, μ` there is an `ε > 0` for which `exp(εM)` is integrable, where
`M` counts the mutations of the founding color before its last lineage disappears.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Corollary 2.7(i). -/
theorem exists_exponential_moment (r : Rates) : ∃ ε : ℝ, 0 < ε ∧
    Integrable (fun n : ℕ => Real.exp (ε * n)) (r.offspring 0).toMeasure := by
  let B := 1 + r.cap 0
  have hB : 0 < B := by dsimp [B]; linarith [r.cap_nonneg 0]
  let e := r.mutation / (2 * B ^ 2)
  have he : 0 < e := div_pos r.mutation_pos (by positivity)
  let z := 1 + e / 2
  have hz : 1 < z := by dsimp [z]; linarith
  have heB : e * B ^ 2 = r.mutation / 2 := by dsimp [e]; field_simp [hB.ne']
  have hU (d k : ℕ) : r.partialG d k z ≤ 1 + e * r.cap k := by
    induction d generalizing k with
    | zero => simp only [partialG, levels, sum_empty]; linarith [mul_nonneg he.le (r.cap_nonneg k)]
    | succ d ih =>
      have hmul := mul_le_mul (ih (k + 1)) (ih k) (r.partialG_nonneg d k (zero_lt_one.trans hz).le)
        (show 0 ≤ 1 + e * r.cap (k + 1) by linarith [mul_nonneg he.le (r.cap_nonneg (k + 1))])
      have hb (j : ℕ) : r.cap j ≤ B := by dsimp [B]; linarith [r.cap_bound j]
      have hsq : r.cap (k + 1) * r.cap k ≤ B ^ 2 := by
        rw [sq]; exact mul_le_mul (hb _) (hb _) (r.cap_nonneg _) hB.le
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq he.le) he.le
      have heq := congrArg (fun x : ℝ => e * x) (r.cap_step k)
      have heq' := congrArg (fun x : ℝ => e * x) heB
      have hrate : r.death + k * r.coal + r.mutation = r.rho k := by unfold rho; ring
      rw [partialG_step, div_le_iff₀ (by linarith [r.rho_pos k])]
      dsimp [z]
      nlinarith only [hmul, hh, heq, heq', hrate]
  refine ⟨Real.log z, Real.log_pos hz, ?_⟩
  have hx (n : ℕ) : Real.exp (Real.log z * n) = z ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hz)]
  simp_rw [hx]
  exact r.pow_integrable_of_bound 0 (zero_lt_one.trans hz).le (fun d => hU d 0)

/-- With positive `α, β, μ`, the offspring count `M` of a single color has an integrable
`p`th power for every natural `p`, in particular an integrable square when `p = 2`.

Sources: derived from Bienvenu and Duchamps, arXiv:2211.02407v2, Corollary 2.7(i). -/
theorem integrable_offspring_pow (r : Rates) (p : ℕ) :
    Integrable (fun n : ℕ => (n : ℝ) ^ p) (r.offspring 0).toMeasure := by
  obtain ⟨ε, hε, hpos⟩ := r.exists_exponential_moment
  apply ProbabilityTheory.integrable_pow_of_integrable_exp_mul hε.ne' hpos _ p
  apply Integrable.of_bound measurable_from_nat.aestronglyMeasurable 1
  apply ae_of_all
  intro n
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (Nat.cast_nonneg n)

/-- For positive `α, β, μ`, extinction of the tree of colors has probability equal to the least
`z ∈ [0,1]` for which the successive offspring continued fractions at `z` converge to `z`.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2 and Theorem 2.5. -/
theorem isLeast_extinction (r : Rates) : IsLeast {x : ℝ | ∃ hx : x ∈ Set.Icc 0 1,
    Tendsto (fun n => r.convergent ⟨x, hx⟩ n 0) atTop (𝓝 x)}
    (GaltonWatson.extinctionProb (r.offspring 0).toMeasure) := by
  convert GaltonWatson.isLeast_extinctionProb (r.offspring 0).toMeasure using 1
  ext x
  constructor
  · rintro ⟨hx, ht⟩
    exact ⟨hx, tendsto_nhds_unique (r.tendsto_convergent_pgf ⟨x, hx⟩ 0) ht⟩
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    have ht := r.tendsto_convergent_pgf ⟨x, hx⟩ 0
    simpa only [Subtype.coe_mk, he] using ht

/-- For positive rates and starting level `k + 1`, the scalar power series of the offspring PGF
has complex coefficient `P(M = n)` in degree `n`, where `M` counts marks before reaching `k`.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5. -/
def offspringSeries (r : Rates) (k : ℕ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n => ((r.offspring k n).toReal : ℂ)

private theorem radius_bound (r : Rates) (k : ℕ) (R : NNReal)
    (hi : Integrable (fun n : ℕ => (R : ℝ) ^ n) (r.offspring k).toMeasure) :
    (R : ℝ≥0∞) ≤ (r.offspringSeries k).radius := by
  rw [← Measure.sum_smul_dirac (r.offspring k).toMeasure] at hi
  have hs := (integrable_sum_dirac_iff (fun n : ℕ => measure_ne_top (r.offspring k).toMeasure
    {n})).mp hi
  apply (r.offspringSeries k).le_radius_of_summable
  have hnorm (n : ℕ) : ‖(R : ℝ) ^ n‖ = (R : ℝ) ^ n := Real.norm_of_nonneg (pow_nonneg R.2 n)
  simpa only [offspringSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
    hnorm, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)] using hs

/-- With positive death, coalescence and mutation rates the Taylor radius of the founding
color's offspring PGF at the origin is strictly greater than one.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5. -/
private theorem one_lt_offspring_radius (r : Rates) : 1 < (r.offspringSeries 0).radius := by
  obtain ⟨ε, hε, hi⟩ := r.exists_exponential_moment
  let R : NNReal := ⟨Real.exp ε, (Real.exp_pos _).le⟩
  have hR : (1 : NNReal) < R := by change (1 : ℝ) < Real.exp ε; exact Real.one_lt_exp_iff.mpr hε
  refine (ENNReal.coe_lt_coe.mpr hR).trans_le (r.radius_bound 0 R ?_)
  change Integrable (fun n : ℕ => Real.exp ε ^ n) _
  simpa only [mul_comm ε, Real.exp_nat_mul] using hi

private theorem high_radius (r : Rates) (R : NNReal) :
    ∃ K : ℕ, (R : ℝ≥0∞) ≤ (r.offspringSeries K).radius := by
  obtain ⟨K, hK⟩ := exists_nat_ge ((r.mutation * R + 2) / r.coal)
  have hρ (k : ℕ) (hk : K ≤ k) : r.mutation * R + 2 ≤ r.rho k := by
    have h := (div_le_iff₀ r.coal_pos).mp (hK.trans (Nat.cast_le.mpr hk))
    unfold rho
    linarith [r.death_pos, r.mutation_pos]
  have hB (d k : ℕ) (hk : K ≤ k) : r.partialG d k R ≤ 2 := by
    induction d generalizing k with
    | zero => norm_num [partialG, levels]
    | succ d ih =>
      rw [partialG_step, div_le_iff₀ (by linarith [r.rho_pos k])]
      have hm := mul_le_mul (ih (k + 1) (by omega)) (ih k hk) (r.partialG_nonneg d k R.2)
        (by norm_num)
      have ht := hρ k hk
      unfold rho at ht ⊢
      linarith [r.mutation_pos]
  exact ⟨K, r.radius_bound K R (r.pow_integrable_of_bound K R.2 (fun d => hB d K le_rfl))⟩

private theorem sum_of_partial_bound (r : Rates) (k : ℕ) {z C : ℝ} (hz : 0 ≤ z)
    (h : ∀ d, r.partialG d k z ≤ C) : Summable (r.gfTerm k z) := by
  have hn (t : Excursion) : 0 ≤ r.gfTerm k z t := mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz _)
  exact summable_of_sum_le hn (c := C) fun s =>
    (sum_le_sum_of_subset_of_nonneg (t := levels (s.sup height))
      (fun t ht => (mem_levels _ _).2 (le_sup ht)) (fun t _ _ => hn t)).trans (h _)

private theorem sum_iff_integrable (r : Rates) (k : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    Summable (r.gfTerm k z) ↔
    Integrable (fun n : ℕ => z ^ n) (r.offspring k).toMeasure := by
  have hn (t : Excursion) : 0 ≤ r.gfTerm k z t := mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz _)
  refine ⟨fun hs => r.pow_integrable_of_bound k hz (fun d => hs.sum_le_tsum _ (fun t _ => hn t)),
    fun hi => ?_⟩
  have h := (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun n : ℕ => pow_nonneg hz n))).1 hi.2
  rw [r.lintegral_offspring] at h
  have hw (t : Excursion) : ENNReal.ofReal (z ^ marks t) * ENNReal.ofReal (r.weight t k) =
      ENNReal.ofReal (r.gfTerm k z t) := by
    rw [gfTerm, ENNReal.ofReal_mul (r.weight_nonneg t k), mul_comm]
  simp_rw [hw] at h
  exact (ENNReal.summable_toReal h.ne).congr fun t => ENNReal.toReal_ofReal (hn t)

private theorem sum_below_radius (r : Rates) (k : ℕ) (x : NNReal)
    (hx : (x : ℝ≥0∞) < (r.offspringSeries k).radius) :
    Summable (r.gfTerm k x) := by
  apply (r.sum_iff_integrable k x.2).2
  rw [← Measure.sum_smul_dirac (r.offspring k).toMeasure]
  apply integrable_sum_dirac_iff (fun n : ℕ => measure_ne_top (r.offspring k).toMeasure {n}) |>.2
  have hn (n : ℕ) : ‖(x : ℝ) ^ n‖ = (x : ℝ) ^ n := Real.norm_of_nonneg (pow_nonneg x.2 n)
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)]
  change Summable (fun n => (r.offspring k n).toReal * ‖(x : ℝ) ^ n‖)
  simp_rw [hn]
  simpa only [offspringSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
    Real.norm_of_nonneg ENNReal.toReal_nonneg] using (r.offspringSeries k).summable_norm_mul_pow hx

private theorem sum_above (r : Rates) (k : ℕ) {z : ℝ} (hs : Summable (r.gfTerm k z)) :
    Summable (r.gfTerm (k + 1) z) := by
  let c := r.weight (.down false) k / (1 + r.rho k)
  have hw : 0 < r.weight (.down false) k := by
    change 0 < (r.death + k * r.coal) / (1 + r.rho k)
    exact div_pos (add_pos_of_pos_of_nonneg r.death_pos
      (mul_nonneg (Nat.cast_nonneg _) r.coal_pos.le)) (by linarith [r.rho_pos k])
  have hc : 0 < c := div_pos hw (by linarith [r.rho_pos k])
  have he (t : Excursion) : r.gfTerm k z (.up t (.down false)) = r.gfTerm (k + 1) z t * c := by
    change r.weight t (k + 1) * r.weight (.down false) k / (1 + r.rho k) *
      z ^ (marks t + 0) = _
    simp only [Nat.add_zero, gfTerm, c]
    ring
  have ht := hs.comp_injective (i := fun t => Excursion.up t (.down false))
    (fun _ _ h => (Excursion.up.inj h).1)
  exact ((ht.congr he).mul_right c⁻¹).congr fun t => by simp [hc.ne']

private theorem gen_denom_pos (r : Rates) (k : ℕ) {z : ℝ} (hz : 0 ≤ z)
    (hs : Summable (r.gfTerm k z)) :
    0 < 1 + r.rho k - r.gen (k + 1) z := by
  have he := r.gen_step_of_sum k hs (r.sum_above k hs)
  have hp : 0 < r.death + k * r.coal + r.mutation * z := by
    have := r.death_pos
    have := r.coal_pos
    have := r.mutation_pos
    positivity
  have hn : 0 ≤ r.gen k z := tsum_nonneg fun t =>
    mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz _)
  by_contra! h
  exact hp.not_ge (he ▸ mul_nonpos_of_nonneg_of_nonpos hn h)

private theorem series_eq_real_of_sum (r : Rates) (k : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hs : Summable (r.gfTerm k z)) :
    (r.offspringSeries k).sum (z : ℂ) = r.gen k z := by
  have hi := (r.sum_iff_integrable k hz).1 hs
  rw [← r.pgf_eq_gen_of_integrable k hi, pgf_def]
  simp only [id_eq]
  rw [(r.offspring k).integral_eq_tsum _ hi, Complex.ofReal_tsum]
  change FormalMultilinearSeries.ofScalarsSum _ _ = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]

private theorem disk_extension (r : Rates) (R : NNReal) :
    ∃ F : ℂ → ℂ, MeromorphicOn F (Metric.ball 0 R) ∧ ∀ z : ℝ, 0 ≤ z →
      Summable (r.gfTerm 0 z) → F (z : ℂ) = (r.gen 0 z : ℂ) := by
  obtain ⟨K, hK⟩ := r.high_radius R
  let P (k : ℕ) := ∃ F : ℂ → ℂ, MeromorphicOn F (Metric.ball 0 R) ∧
    ∀ z : ℝ, 0 ≤ z → Summable (r.gfTerm k z) → F (z : ℂ) = (r.gen k z : ℂ)
  have hbase : P K := by
    refine ⟨(r.offspringSeries K).sum, ?_, r.series_eq_real_of_sum K⟩
    apply (r.offspringSeries K).analyticOnNhd.meromorphicOn.mono_set
    rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball hK
  have hstep (k : ℕ) (h : P (k + 1)) : P k := by
    obtain ⟨F, hF, hzF⟩ := h
    refine ⟨fun z => ((r.death + k * r.coal : ℝ) + (r.mutation : ℂ) * z) /
        ((1 + r.rho k : ℝ) - F z), ?_, ?_⟩
    · intro x hx
      exact ((MeromorphicAt.const _ x).add ((MeromorphicAt.const _ x).mul (MeromorphicAt.id x))).div
        ((MeromorphicAt.const _ x).sub (hF x hx))
    · intro z hz hs
      dsimp only
      have ht := r.sum_above k hs
      rw [hzF z hz ht]
      have he := (eq_div_iff (r.gen_denom_pos k hz hs).ne').mpr (r.gen_step_of_sum k hs ht)
      exact_mod_cast he.symm
  have hdown (d k : ℕ) (hk : k + d = K) : P k := by
    induction d generalizing k with
    | zero => exact (show k = K by omega) ▸ hbase
    | succ d ih => exact hstep k (ih (k + 1) (by omega))
  exact hdown K 0 (Nat.zero_add _)

private def markedComb : ℕ → Excursion
  | 0 => .down false
  | n + 1 => .up (.down true) (markedComb n)

private theorem comb_marks (n : ℕ) : marks (markedComb n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [markedComb, marks, ih, Nat.add_comm]

private theorem comb_lower (r : Rates) (n : ℕ) : r.weight (.down false) 0 *
    (r.weight (.down true) 1 / (1 + r.rho 0)) ^ n ≤ (r.offspring 0 n).toReal := by
  have hw (j : ℕ) : r.weight (markedComb j) 0 = r.weight (.down false) 0 *
      (r.weight (.down true) 1 / (1 + r.rho 0)) ^ j := by
    induction j with
    | zero => simp [markedComb]
    | succ j ih =>
      change r.weight (.down true) 1 * r.weight (markedComb j) 0 / (1 + r.rho 0) = _
      rw [ih, pow_succ]
      ring
  rw [← hw, ← ENNReal.toReal_ofReal (r.weight_nonneg (markedComb n) 0)]
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top ((r.offspring 0).apply_ne_top n)).2
  rw [offspring, PMF.map_apply]
  classical
  let f (t : Excursion) : ℝ≥0∞ :=
    @ite ℝ≥0∞ (n = marks t) (Classical.propDecidable _) (r.historyLaw 0 t) 0
  change ENNReal.ofReal (r.weight (markedComb n) 0) ≤ ∑' t, f t
  calc
    _ = f (markedComb n) := by simp only [f, comb_marks, ite_true]; rfl
    _ ≤ _ := (CompleteLattice.summable (f := f)).le_tsum' (markedComb n)

/-- For positive `α, β, μ`, the founding color's offspring power series has finite radius:
a history consisting of `n` splits each followed by a mutation, then an unmarked final death,
has probability bounded below by a positive constant times a positive geometric weight.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5; geometric lower bound derived
here from the marked transition probabilities of §2.1. -/
private theorem offspring_radius_lt_top (r : Rates) : (r.offspringSeries 0).radius < ⊤ := by
  let a := r.weight (.down false) 0
  let q := r.weight (.down true) 1 / (1 + r.rho 0)
  have ha : 0 < a := by
    dsimp [a, weight]
    simpa using div_pos r.death_pos (show 0 < 1 + r.rho 0 by linarith [r.rho_pos 0])
  have hq : 0 < q := div_pos (div_pos r.mutation_pos (by linarith [r.rho_pos 1]))
    (by linarith [r.rho_pos 0])
  let R : NNReal := ⟨q⁻¹, (inv_pos.mpr hq).le⟩
  apply lt_of_le_of_lt (b := (R : ℝ≥0∞)) _ ENNReal.coe_lt_top
  by_contra! h
  have hs := (r.offspringSeries 0).summable_norm_mul_pow h
  have hge (n : ℕ) : a ≤ ‖r.offspringSeries 0 n‖ * (R : ℝ) ^ n := by
    rw [offspringSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    calc
      a = (a * q ^ n) * (q⁻¹) ^ n := by
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq.ne', one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (r.comb_lower n) (pow_nonneg R.2 n)
  exact (not_le.mpr ha) (ge_of_tendsto' hs.tendsto_atTop_zero hge)

private theorem sum_right_step (r : Rates) (k : ℕ) {x : ℝ} (hx : 0 < x)
    (hs : Summable (r.gfTerm k x))
    (h : ∃ b > x, Summable (r.gfTerm (k + 1) b)) : ∃ b > x, Summable (r.gfTerm k b) := by
  obtain ⟨b, hb, hsum⟩ := h
  have hmaj (t : Excursion) (y : ℝ) (hy : y ∈ Set.Icc 0 b) :
      ‖r.gfTerm (k + 1) y t‖ ≤ r.gfTerm (k + 1) b t := by
    unfold gfTerm
    rw [Real.norm_of_nonneg (mul_nonneg (r.weight_nonneg _ _) (pow_nonneg hy.1 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hy.2 _) (r.weight_nonneg _ _)
  have hc : ContinuousAt (r.gen (k + 1)) x := by
    apply ContinuousOn.continuousAt (s := Set.Icc 0 b) _ (Icc_mem_nhds hx hb)
    exact continuousOn_tsum (fun t => ((continuous_const.mul (continuous_id.pow _))).continuousOn)
      hsum hmaj
  have hlt : r.gen (k + 1) x < 1 + r.rho k := by linarith [r.gen_denom_pos k hx.le hs]
  have hev : ∀ᶠ y in 𝓝[>] x, x < y ∧ y < b ∧ r.gen (k + 1) y < 1 + r.rho k := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb),
      nhdsWithin_le_nhds (hc.eventually_lt_const hlt)] with y h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩
  obtain ⟨y, hxy, hyb, hgy⟩ := hev.exists
  have hy := hx.trans hxy
  have hyS : Summable (r.gfTerm (k + 1) y) := .of_norm_bounded hsum
    (fun t => hmaj t y ⟨hy.le, hyb.le⟩)
  let U := (r.death + k * r.coal + r.mutation * y) / (1 + r.rho k - r.gen (k + 1) y)
  have hD : 0 < 1 + r.rho k - r.gen (k + 1) y := by linarith
  have hU : 0 ≤ U := div_nonneg (add_nonneg (add_nonneg r.death_pos.le
    (mul_nonneg (Nat.cast_nonneg _) r.coal_pos.le)) (mul_nonneg r.mutation_pos.le hy.le)) hD.le
  have hn : 0 ≤ r.gen (k + 1) y := tsum_nonneg fun t =>
    mul_nonneg (r.weight_nonneg _ _) (pow_nonneg hy.le _)
  have he : U * (1 + r.rho k - r.gen (k + 1) y) = r.death + k * r.coal + r.mutation * y :=
    (eq_div_iff hD.ne').mp rfl
  refine ⟨y, hxy, r.sum_of_partial_bound k hy.le (C := U) ?_⟩
  intro d
  induction d with
  | zero => simpa [partialG, levels] using hU
  | succ d ih =>
    rw [partialG_step, div_le_iff₀ (by linarith [r.rho_pos k])]
    have hle : r.partialG d (k + 1) y ≤ r.gen (k + 1) y := hyS.sum_le_tsum _
      (fun t _ => mul_nonneg (r.weight_nonneg t _) (pow_nonneg hy.le _))
    linarith only [he, mul_le_mul hle ih (r.partialG_nonneg d k hy.le) hn]

private theorem not_sum_at_radius (r : Rates) (R : NNReal) (hR : 0 < (R : ℝ))
    (hRad : (R : ℝ≥0∞) = (r.offspringSeries 0).radius) : ¬ Summable (r.gfTerm 0 R) := by
  intro hs
  have hall (k : ℕ) : Summable (r.gfTerm k R) := by
    induction k with
    | zero => exact hs
    | succ k ih => exact r.sum_above k ih
  obtain ⟨K, hK⟩ := r.high_radius (R + 2)
  have hbase : ∃ b > (R : ℝ), Summable (r.gfTerm K b) := by
    refine ⟨((R + 1 : NNReal) : ℝ), by simp, r.sum_below_radius K _ (lt_of_lt_of_le ?_ hK)⟩
    exact ENNReal.coe_lt_coe.mpr (add_lt_add_right (by norm_num : (1 : NNReal) < 2) R)
  have hdown (d k : ℕ) (hk : k + d = K) : ∃ b > (R : ℝ), Summable (r.gfTerm k b) := by
    induction d generalizing k with
    | zero => exact (show k = K by omega) ▸ hbase
    | succ d ih => exact r.sum_right_step k hR (hall k) (ih (k + 1) (by omega))
  obtain ⟨x, hx, hsum⟩ := hdown K 0 (Nat.zero_add _)
  let b : NNReal := ⟨x, (hR.trans hx).le⟩
  have hbr : R < b := hx
  have hb := r.radius_bound 0 b ((r.sum_iff_integrable 0 b.2).1 hsum)
  exact (ENNReal.coe_lt_coe.mpr hbr).not_ge (hRad ▸ hb)

/-- For positive `α, β, μ`, the radius `R` of the color offspring PGF is finite and greater
than one. On every complex disk about zero with radius larger than `R`, the PGF admits a
meromorphic continuation with a pole at the positive real point `R`. Agreement is with the
sum of the offspring power series on the nonnegative real interval below `R`.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5. -/
private theorem pole_on_disks (r : Rates) :
    ∃ R : NNReal, 1 < R ∧ (R : ℝ≥0∞) = (r.offspringSeries 0).radius ∧
    ∀ A : NNReal, R < A → ∃ F : ℂ → ℂ, MeromorphicOn F (Metric.ball 0 A) ∧
      (∀ x : NNReal, x < R → F (x : ℂ) = (r.offspringSeries 0).sum (x : ℂ)) ∧
      meromorphicOrderAt F (R : ℂ) < 0 := by
  let R := (r.offspringSeries 0).radius.toNNReal
  have hR := ENNReal.coe_toNNReal r.offspring_radius_lt_top.ne
  have h1 : 1 < R := ENNReal.coe_lt_coe.mp (hR ▸ r.one_lt_offspring_radius)
  have hp : 0 < (R : ℝ) := (show (1 : ℝ) < R from h1) |> lt_trans zero_lt_one
  refine ⟨R, h1, hR, ?_⟩
  intro A hA
  obtain ⟨F, hF, hmatch⟩ := r.disk_extension A
  have hxs (x : NNReal) (hx : x < R) := r.sum_below_radius 0 x
    (lt_of_lt_of_eq (ENNReal.coe_lt_coe.mpr hx) hR)
  refine ⟨F, hF, fun x hx => (hmatch x x.2 (hxs x hx)).trans
    (r.series_eq_real_of_sum 0 x x.2 (hxs x hx)).symm, ?_⟩
  by_contra! hreg
  have hmem : (R : ℂ) ∈ Metric.ball (0 : ℂ) A := by
    simpa [Metric.mem_ball, Complex.norm_real, Real.norm_of_nonneg R.2] using
      (show (R : ℝ) < A from hA)
  obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (hF _ hmem) hreg
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[<] (R : ℝ)) (𝓝[≠] (R : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun he => (show y < R from hy).ne (Complex.ofReal_injective he)
  apply r.not_sum_at_radius R hp hR
  apply r.sum_of_partial_bound 0 R.2 (C := ‖c‖)
  intro d
  have hcont : Continuous (fun y : ℝ => r.partialG d 0 y) := by unfold partialG gfTerm; fun_prop
  have hnb : (𝓝[<] (R : ℝ)).NeBot := nhdsLT_neBot (R : ℝ)
  refine le_of_tendsto_of_tendsto (b := 𝓝[<] (R : ℝ)) hcont.continuousWithinAt (hc.comp ht).norm ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hp)] with y hy hy₀
  let x : NNReal := ⟨y, le_of_lt hy₀⟩
  have hs := hxs x (show x < R from hy)
  have hn (t : Excursion) : 0 ≤ r.gfTerm 0 y t :=
    mul_nonneg (r.weight_nonneg _ _) (pow_nonneg x.2 _)
  have he := hmatch y x.2 hs
  change r.partialG d 0 y ≤ ‖F (y : ℂ)‖
  rw [he, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ r.gen 0 y from tsum_nonneg hn)]
  exact hs.sum_le_tsum _ (fun t _ => hn t)

-- Agreement on a short positive real interval determines meromorphic germs throughout a disk.
private theorem same_germ {b : ℝ} (hb : 0 < b) {F G : ℂ → ℂ}
    (hF : MeromorphicOn F (Metric.ball 0 b)) (hG : MeromorphicOn G (Metric.ball 0 b))
    (he : ∀ᶠ x : ℝ in 𝓝[>] 0, F (x : ℂ) = G x) {z : ℂ} (hz : z ∈ Metric.ball 0 b) :
    F =ᶠ[𝓝[≠] z] G := by
  have h0 : (0 : ℂ) ∈ Metric.ball 0 b := Metric.mem_ball_self hb
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousWithinAt, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne'
  have hfg : F =ᶠ[𝓝[≠] 0] G := ((hF 0 h0).frequently_eq_iff_eventuallyEq (hG 0 h0)).1 <| by
    intro hneg
    exact he.frequently (ht.eventually hneg)
  have ho : meromorphicOrderAt (F - G) 0 = ⊤ := meromorphicOrderAt_eq_top_iff.2
    (hfg.mono fun y hy => sub_eq_zero.mpr hy)
  have hz' := (hF.sub hG).meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball (0 : ℂ) b).isPreconnected h0 hz ho
  exact (meromorphicOrderAt_eq_top_iff.1 hz').mono fun y hy => sub_eq_zero.mp hy

/-- For strictly positive death, coalescence and mutation rates `α, β, μ`, let `p` be the
complex power series with coefficients `P(M = n)` of the founding color's offspring count.
There is a finite real `R > 1` equal to its convergence radius and a single meromorphic function
on the complex plane that equals the sum of `p` on `|z| < R` and has a pole at `z = R`.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5. -/
theorem offspring_pgf_pole (r : Rates) :
    ∃ R : NNReal, 1 < R ∧ (R : ℝ≥0∞) = (r.offspringSeries 0).radius ∧
    ∃ F : ℂ → ℂ, Meromorphic F ∧ Set.EqOn F (r.offspringSeries 0).sum (Metric.ball 0 R) ∧
      meromorphicOrderAt F (R : ℂ) < 0 := by
  classical
  obtain ⟨R, h1, hRad, h⟩ := r.pole_on_disks
  let b (a : NNReal) := R + 1 + a
  have hb (a : NNReal) : R < b a := (lt_add_one R).trans_le (le_add_of_nonneg_right a.2)
  have hp : 0 < (R : ℝ) := lt_trans zero_lt_one (show (1 : ℝ) < R from h1)
  let U (a : NNReal) := Metric.ball (0 : ℂ) (b a : ℝ)
  choose g hg he hPole using fun a => h (b a) (hb a)
  let S := (r.offspringSeries 0).sum
  have hreal (a : NNReal) : ∀ᶠ x : ℝ in 𝓝[>] 0, g a x = S x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hp)] with x hx hxR
    exact he a ⟨x, le_of_lt hx⟩ hxR
  have hnorm (z : ℂ) : z ∈ U ‖z‖₊ := by
    change dist z 0 < (b ‖z‖₊ : ℝ)
    simp only [dist_zero_right, b, NNReal.coe_add, NNReal.coe_one, coe_nnNorm]
    linarith
  let F (z : ℂ) := toMeromorphicNFAt (g ‖z‖₊) z z
  have hloc (a : NNReal) {x : ℂ} (hx : x ∈ U a) :
      F =ᶠ[𝓝 x] toMeromorphicNFOn (g a) (U a) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
    let D := min (b a : ℝ) (b ‖z‖₊ : ℝ)
    have hpos : 0 < D := lt_min (hp.trans (hb a)) (hp.trans (hb ‖z‖₊))
    have hboth := same_germ hpos ((hg ‖z‖₊).mono_set (Metric.ball_subset_ball (min_le_right ..)))
      ((hg a).mono_set (Metric.ball_subset_ball (min_le_left ..)))
      (by filter_upwards [hreal ‖z‖₊, hreal a] with y hy hy' using hy.trans hy'.symm)
      (show z ∈ Metric.ball (0 : ℂ) D by
        apply Metric.mem_ball.mpr
        exact lt_min (Metric.mem_ball.mp hz) (Metric.mem_ball.mp (hnorm z)))
    exact (toMeromorphicNFAt_eventuallyEq_nhds_congr hboth).eq_of_nhds.trans
      (toMeromorphicNFOn_eq_toMeromorphicNFAt (hg a) hz).symm
  have hmer (x : ℂ) : MeromorphicAt F x := (hg ‖x‖₊ x (hnorm x)).congr
    (((hloc _ (hnorm x)).filter_mono nhdsWithin_le_nhds).trans
      ((hg _).toMeromorphicNFOn_eq_self_on_nhdsNE (hnorm x))).symm
  refine ⟨R, h1, hRad, F, hmer, ?_, ?_⟩
  · have hS : AnalyticOnNhd ℂ S (Metric.ball 0 R) := by
      rw [← Metric.eball_coe, hRad]
      exact (r.offspringSeries 0).analyticOnNhd
    intro x hx
    have hgerm := same_germ hp ((hg ‖x‖₊).mono_set (Metric.ball_subset_ball (hb _).le))
      hS.meromorphicOn (hreal ‖x‖₊) hx
    exact (toMeromorphicNFAt_eventuallyEq_nhds_congr hgerm).eq_of_nhds.trans
      (congrFun (toMeromorphicNFAt_eq_self.mpr (hS x hx).meromorphicNFAt) x)
  · have hx := hnorm (R : ℂ)
    have hh := ((hloc _ hx).filter_mono nhdsWithin_le_nhds).trans
      ((hg _).toMeromorphicNFOn_eq_self_on_nhdsNE hx)
    rw [meromorphicOrderAt_congr hh]
    exact hPole _

end Rates

end Phylogenetics.BranchingCoalescing
