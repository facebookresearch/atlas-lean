/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Topology.Algebra.InfiniteSum.Real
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
  /-- Death rate per lineage. -/
  death : ℝ
  /-- Half the merge rate per unordered pair of the same color. -/
  coal : ℝ
  /-- Mutation rate per lineage. -/
  mutation : ℝ
  death_pos : 0 < death
  coal_pos : 0 < coal
  mutation_pos : 0 < mutation

namespace Rates

variable (r : Rates)

private def rho (k : ℕ) : ℝ := r.death + r.mutation + k * r.coal

private theorem rho_pos (k : ℕ) : 0 < r.rho k := by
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

private def weight : Excursion → ℕ → ℝ
  | .down b, k => (if b then r.mutation else r.death + k * r.coal) / (1 + r.rho k)
  | .up x y, k => weight x (k + 1) * weight y k / (1 + r.rho k)

private theorem weight_nonneg (t : Excursion) (k : ℕ) : 0 ≤ r.weight t k := by
  induction t generalizing k with
  | down b =>
    have := r.death_pos
    have := r.coal_pos
    have := r.mutation_pos
    have := r.rho_pos k
    cases b <;> simp only [weight, Bool.false_eq_true, ite_false, ite_true] <;> positivity
  | up x y ihx ihy => exact div_nonneg (mul_nonneg (ihx _) (ihy _)) (by linarith [r.rho_pos k])

private def gfTerm (k : ℕ) (z : ℝ) (t : Excursion) : ℝ := r.weight t k * z ^ marks t

private def partialG (d k : ℕ) (z : ℝ) : ℝ := ∑ t ∈ levels d, r.gfTerm k z t

private theorem partialG_nonneg (d k : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ r.partialG d k z :=
  sum_nonneg fun t _ => mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz _)

private theorem partialG_step (d k : ℕ) (z : ℝ) :
    r.partialG (d + 1) k z = (r.death + k * r.coal + r.mutation * z +
      r.partialG d (k + 1) z * r.partialG d k z) / (1 + r.rho k) := by
  unfold partialG
  rw [sum_succ]
  simp only [gfTerm, weight, marks, Bool.false_eq_true, ite_false, ite_true, pow_one, pow_zero,
    mul_one, pow_add]
  simp_rw [show ∀ a b c d e : ℝ, a * b / e * (c * d) = (a * c) * (b * d) / e by
    intros; ring, ← sum_div, ← mul_sum, ← sum_mul]
  ring

private theorem partialG_le_one (d k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    r.partialG d k z ≤ 1 := by
  induction d generalizing k with
  | zero => simp [partialG, levels]
  | succ d ih =>
    rw [partialG_step, div_le_iff₀ (by linarith [r.rho_pos k])]
    have hp := mul_le_mul (ih (k + 1)) (ih k) (r.partialG_nonneg d k hz.1) (by norm_num)
    unfold rho
    linarith [mul_le_mul_of_nonneg_left hz.2 r.mutation_pos.le]

private def gen (k : ℕ) (z : ℝ) : ℝ := ∑' t, r.gfTerm k z t

private theorem gfTerm_summable (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Summable (r.gfTerm k z) := by
  have hn : ∀ t, 0 ≤ r.gfTerm k z t := fun t =>
    mul_nonneg (r.weight_nonneg t k) (pow_nonneg hz.1 _)
  apply summable_of_sum_le hn (c := 1)
  intro s
  calc
    _ ≤ r.partialG (s.sup height) k z := sum_le_sum_of_subset_of_nonneg
      (fun t ht => (mem_levels _ _).2 (le_sup ht)) (fun t _ _ => hn t)
    _ ≤ 1 := r.partialG_le_one _ _ hz

private theorem gen_limit (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun d => r.partialG d k z) atTop (𝓝 (r.gen k z)) :=
  (r.gfTerm_summable k hz).hasSum.comp levels_tendsto

private theorem gen_mem (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    r.gen k z ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (r.gen_limit k hz) (Eventually.of_forall fun d =>
    ⟨r.partialG_nonneg d k hz.1, r.partialG_le_one d k hz⟩)

private theorem gen_step (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    r.gen k z * (1 + r.rho k - r.gen (k + 1) z) = r.death + k * r.coal + r.mutation * z := by
  have h := (r.gen_limit k hz).comp (tendsto_add_atTop_nat 1)
  have h' := (tendsto_const_nhds (x := r.death + k * r.coal + r.mutation * z)).add
    ((r.gen_limit (k + 1) hz).mul (r.gen_limit k hz))
  have he : r.gen k z = _ := tendsto_nhds_unique h
    ((h'.div_const (1 + r.rho k)).congr (fun d => (r.partialG_step d k z).symm))
  have he' := (eq_div_iff (by linarith [r.rho_pos k] : 1 + r.rho k ≠ 0)).mp he
  linarith only [he']

private def ratioProd (k n : ℕ) : ℝ := ∏ i ∈ range n, (r.rho (k + i))⁻¹

private theorem prod_nonneg (k n : ℕ) : 0 ≤ r.ratioProd k n :=
  Finset.prod_nonneg fun i _ => (inv_pos.mpr (r.rho_pos (k + i))).le

private theorem prod_summable (k : ℕ) : Summable (r.ratioProd k) := by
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

private theorem prod_shift (k n : ℕ) :
    r.ratioProd k (n + 1) = (r.rho k)⁻¹ * r.ratioProd (k + 1) n := by
  simp only [ratioProd, prod_range_succ', Nat.add_zero]
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [show k + (i + 1) = k + 1 + i by omega]

private theorem gen_one (k : ℕ) : r.gen k 1 = 1 := by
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

private def historyLaw (k : ℕ) : PMF Excursion := by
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
@[no_expose] def offspring (k : ℕ) : PMF ℕ := (r.historyLaw k).map marks

open MeasureTheory MathlibExt.Probability

private theorem pgf_eq_gen (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    pgf id (r.offspring k).toMeasure z = r.gen k z := by
  letI : MeasurableSpace Excursion := ⊤
  letI : DiscreteMeasurableSpace Excursion := ⟨rfl⟩
  have hm : Measurable marks := measurable_of_discrete
  have hi := integrable_pow_of_abs_le_one (μ := (r.historyLaw k).toMeasure) hm
    (show |z| ≤ 1 by rwa [abs_of_nonneg hz.1])
  rw [pgf_def, offspring, ← PMF.toMeasure_map _ _ hm,
    integral_map hm.aemeasurable (measurable_from_nat.aestronglyMeasurable)]
  simpa only [id_eq, gen, gfTerm, historyLaw, smul_eq_mul,
    ENNReal.toReal_ofReal (r.weight_nonneg _ _)] using
    (r.historyLaw k).integral_eq_tsum (fun t => z ^ marks t) hi

/-- Finite continued fraction for positive rates `α, β, μ` and `0 ≤ z ≤ 1`. Starting at
level `k + 1`, the depth-zero tail is zero. Each additional level replaces its deeper
tail `u` with `(α + kβ + μz) / (1 + α + μ + kβ - u)`.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5. -/
def convergent (z : unitInterval) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | n + 1, k => (r.death + k * r.coal + r.mutation * z) /
      (1 + (r.death + r.mutation + k * r.coal) - convergent z n (k + 1))

private theorem convergent_error (z : unitInterval) (n k : ℕ) :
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
      fold r.rho k
      rw [sub_div' _ _ _ hp.ne', div_left_inj' hp.ne']
      linarith only [r.gen_step k z.2]
    rw [hd, prod_shift, ← div_eq_inv_mul]
    refine ⟨div_nonneg (mul_nonneg hg.1 hlo) hp.le, ?_⟩
    apply div_le_div₀ (r.prod_nonneg _ _) _ (r.rho_pos k) hD
    simpa only [one_mul] using mul_le_mul hg.2 hhi hlo zero_le_one

/-- For positive rates `α, β, μ`, any starting level `k + 1`, and `z ∈ [0,1]`, the
finite continued fractions with zero terminal tail converge to the probability generating
function of the number of mutations before the chain first reaches `k`. Taking `k = 0`
gives the offspring generating function of the founding color.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5, continued fraction on `[0,1]`.
-/
theorem tendsto_convergent_pgf (z : unitInterval) (k : ℕ) :
    Tendsto (fun n => r.convergent z n k) atTop (𝓝 (pgf id (r.offspring k).toMeasure z)) := by
  rw [r.pgf_eq_gen k z.2]
  have h0 : Tendsto (fun n => r.gen k z - r.convergent z n k) atTop (𝓝 0) :=
    squeeze_zero (fun n => (r.convergent_error z n k).1)
      (fun n => (r.convergent_error z n k).2) (r.prod_summable k).tendsto_atTop_zero
  simpa using (tendsto_const_nhds (x := r.gen k z)).sub h0

end Rates

end Phylogenetics.BranchingCoalescing
