/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Maximum-diversity soft clustering

A batch label encodes one one-hot covariate. The observed table and the product-of-margins
expected table have the same margins. Their count-scale relative entropy vanishes exactly at
independence. The assignment step freezes the tables: it does **not** minimize over tables that
change with the candidate column. The centroid step normalizes a nonzero weighted sum; if that
sum vanishes every unit centroid ties.

Source: I. Korsunsky et al., “Fast, sensitive, and accurate integration of single cell data with
Harmony”, *Nature Methods* 16 (2019), 1289–1296, doi:10.1038/s41592-019-0619-0. Online Methods
§2, equations (3)–(7) and Algorithm 2. The positive `log (O / E)` cost gives an *inverse* ratio
`(E / O) ^ θ` in the update, as in the log-stationarity equation and §2.6.3, not the forward
ratio printed in equation (8). The theorem uses positive frozen counts without pseudocounts.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Optimization.MaxDiversitySoftClustering

open Finset Real
open scoped RealInnerProductSpace

variable {I B K V : Type*} [Fintype I] [Fintype B] [Fintype K] [DecidableEq B]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The paper's feasible set: unit vectors and strictly positive, normalized columns. -/
structure Feasible (Z : I → V) (Y : K → V) (R : K → I → ℝ) : Prop where
  norm_cell (i : I) : ‖Z i‖ = 1
  norm_centroid (k : K) : ‖Y k‖ = 1
  pos (k : K) (i : I) : 0 < R k i
  sum_column (i : I) : ∑ k, R k i = 1

/-- Number of cells with the given batch label. -/
def batchSize (batch : I → B) (b : B) : ℕ := (univ.filter (batch · = b)).card

/-- Soft count of cells in batch `b` assigned to cluster `k` (equation (5)). -/
def observed (batch : I → B) (R : K → I → ℝ) (b : B) (k : K) : ℝ :=
  ∑ i with batch i = b, R k i

/-- Expected count under independence: batch frequency times cluster mass (equation (6)). -/
def expected (batch : I → B) (R : K → I → ℝ) (b : B) (k : K) : ℝ :=
  (batchSize batch b : ℝ) / Fintype.card I * ∑ i, R k i

omit [Fintype K] in
/-- Summing observed counts over batches recovers the cluster mass. -/
theorem sum_observed_batch (batch : I → B) (R : K → I → ℝ) (k : K) :
    ∑ b, observed batch R b k = ∑ i, R k i := sum_fiberwise univ batch (R k)

omit [Fintype K] in
/-- Summing expected counts over batches recovers the same cluster mass. -/
theorem sum_expected_batch [Nonempty I] (batch : I → B) (R : K → I → ℝ) (k : K) :
    ∑ b, expected batch R b k = ∑ i, R k i := by
  have h : ∑ b, (batchSize batch b : ℝ) = Fintype.card I := by
    simpa [batchSize] using sum_fiberwise univ batch (fun _ => (1 : ℝ))
  have hN : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [expected, ← sum_mul, ← sum_div, h, div_self hN, one_mul]

omit [Fintype B] in
/-- Summing observed counts over clusters counts each cell in the batch once. -/
theorem sum_observed_cluster (batch : I → B) {R : K → I → ℝ} (hR : ∀ i, ∑ k, R k i = 1)
    (b : B) : ∑ k, observed batch R b k = batchSize batch b := by
  simp only [observed, sum_comm (s := univ) (t := univ.filter (batch · = b)), hR]
  simp [batchSize]

omit [Fintype B] in
/-- The expected row sum is also the size of its batch. -/
theorem sum_expected_cluster [Nonempty I] (batch : I → B) {R : K → I → ℝ}
    (hR : ∀ i, ∑ k, R k i = 1) (b : B) : ∑ k, expected batch R b k = batchSize batch b := by
  simp only [expected, ← mul_sum, sum_comm (s := (univ : Finset K)), hR, sum_const, card_univ,
    nsmul_eq_mul, mul_one]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [Fintype B] [Fintype K] in
/-- With strictly positive assignments the two counts in a cell's own batch are positive, so
its full-table log ratio needs no convention at zero. This need not hold for held-out tables. -/
theorem counts_pos_at_cell (batch : I → B) {R : K → I → ℝ} (hR : ∀ k i, 0 < R k i)
    (i : I) (k : K) : 0 < observed batch R (batch i) k ∧ 0 < expected batch R (batch i) k := by
  have hmem : i ∈ univ.filter (batch · = batch i) := by simp
  let : Nonempty I := ⟨i⟩
  have hb : 0 < batchSize batch (batch i) := card_pos.mpr ⟨i, hmem⟩
  refine ⟨sum_pos (fun j _ => hR k j) ⟨i, hmem⟩, ?_⟩
  exact mul_pos (div_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr Fintype.card_pos))
    (sum_pos (fun j _ => hR k j) univ_nonempty)

/-- Count-scale relative entropy of the observed table against the independent table. -/
def diversity (batch : I → B) (R : K → I → ℝ) : ℝ :=
  ∑ b, ∑ k, observed batch R b k * log (observed batch R b k / expected batch R b k)

/-- Reindex the count-scale KL by cells (equation (7)). Evaluation at `batch i` is the dot
product with the one-hot vector of cell `i`. This finite-sum identity needs no positivity. -/
theorem diversity_eq_sum_cells (batch : I → B) (R : K → I → ℝ) :
    diversity batch R = ∑ i, ∑ k, R k i *
      log (observed batch R (batch i) k / expected batch R (batch i) k) := by
  let L := fun b k => log (observed batch R b k / expected batch R b k)
  change (∑ b, ∑ k, observed batch R b k * L b k) = ∑ i, ∑ k, R k i * L (batch i) k
  rw [sum_comm, sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_fiberwise univ batch (fun i => R k i * L (batch i) k)]
  refine sum_congr rfl fun b _ => ?_
  unfold observed
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

/-- Equation (7) in one-hot vector notation. The row selector is `Pi.single (batch i) 1`. -/
theorem diversity_eq_oneHot_dot (batch : I → B) (R : K → I → ℝ) :
    diversity batch R = ∑ i, ∑ k, R k i * dotProduct (Pi.single (batch i) 1 : B → ℝ)
      (fun b => log (observed batch R b k / expected batch R b k)) := by
  simpa only [single_dotProduct, one_mul] using diversity_eq_sum_cells batch R

open InformationTheory (klFun klFun_nonneg klFun_eq_zero_iff)

/-- The mass correction `+q-p` makes the pointwise KL summand nonnegative, even at `p = 0`. -/
private theorem corrected_term {p q : ℝ} (hs : q = 0 → p = 0) :
    p * log (p / q) + q - p = q * klFun (p / q) := by
  by_cases hq : q = 0
  · simp [hq, hs hq]
  · unfold klFun
    field_simp

private theorem finite_gibbs {α : Type*} [Fintype α] (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hs : ∀ a, q a = 0 → p a = 0)
    (hm : ∑ a, p a = ∑ a, q a) :
    0 ≤ ∑ a, p a * log (p a / q a) ∧
      ((∑ a, p a * log (p a / q a)) = 0 ↔ ∀ a, p a = q a) := by
  have hterm a := mul_nonneg (hq a) (klFun_nonneg (div_nonneg (hp a) (hq a)))
  have heq : ∑ a, q a * klFun (p a / q a) = ∑ a, p a * log (p a / q a) := by
    simp only [← corrected_term (hs _), sum_sub_distrib, sum_add_distrib, hm, add_sub_cancel_right]
  rw [← heq]
  refine ⟨sum_nonneg fun a _ => hterm a, ?_, ?_⟩
  · intro h a
    have hz := (sum_eq_zero_iff_of_nonneg fun j _ => hterm j).1 h a (mem_univ a)
    rcases mul_eq_zero.1 hz with hq0 | hf
    · exact (hs a hq0).trans hq0.symm
    · by_cases hq0 : q a = 0
      · exact (hs a hq0).trans hq0.symm
      · exact (div_eq_one_iff_eq hq0).1 ((klFun_eq_zero_iff (div_nonneg (hp a) (hq a))).1 hf)
  · intro h
    rw [heq]
    exact sum_eq_zero fun a _ => by
      by_cases hz : q a = 0 <;> simp [h a, hz]

/-- Gibbs' inequality for soft counts, with its equality case. Empty batches need no smoothing:
their observed and expected entries both vanish. The result even allows zero assignments. -/
theorem diversity_nonneg_eq_zero_iff [Nonempty I] (batch : I → B) {R : K → I → ℝ}
    (hR : ∀ k i, 0 ≤ R k i) : 0 ≤ diversity batch R ∧
      (diversity batch R = 0 ↔ ∀ b k, observed batch R b k = expected batch R b k) := by
  let p := fun a : B × K => observed batch R a.1 a.2
  let q := fun a : B × K => expected batch R a.1 a.2
  have hp a : 0 ≤ p a := sum_nonneg fun i _ => hR _ i
  have hq a : 0 ≤ q a := mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => hR _ i)
  have hs (a : B × K) : q a = 0 → p a = 0 := by
    intro hz
    rcases mul_eq_zero.1 hz with hb | hk
    · rcases div_eq_zero_iff.1 hb with hb | hN
      · have he : (univ.filter (batch · = a.1)) = ∅ := card_eq_zero.1 (Nat.cast_eq_zero.1 hb)
        simp [p, observed, he]
      · exact (Fintype.card_ne_zero (α := I) (Nat.cast_eq_zero.1 hN)).elim
    · have h0 := (sum_eq_zero_iff_of_nonneg fun i _ => hR a.2 i).1 hk
      exact sum_eq_zero fun i _ => h0 i (mem_univ i)
  have hm : ∑ a, p a = ∑ a, q a := by
    simp only [Fintype.sum_prod_type, p, q]
    rw [sum_comm, sum_comm (f := expected batch R)]
    simp only [sum_observed_batch, sum_expected_batch]
  simpa only [Fintype.sum_prod_type, Prod.forall, p, q, diversity] using
    finite_gibbs p q hp hq hs hm

/-- Per-cell linear cost with *fixed* tables, using only the row of the cell's batch. -/
def frozenCost (σ θ : ℝ) (z : V) (Y : K → V) (o e : K → ℝ) (k : K) : ℝ :=
  2 * (1 - ⟪Y k, z⟫) + σ * θ * log (o k / e k)

/-- Linear cost plus negative Shannon entropy, with `0 log 0 = 0` on the simplex boundary. -/
def cellObjective (σ : ℝ) (c r : K → ℝ) : ℝ := ∑ k, (r k * c k + σ * (r k * log (r k)))

/-- Equation (3): squared Euclidean distortion, negative entropy, and diversity in count units.
The clustering problem minimizes this on `Feasible Z Y R`, with `σ > 0` and `θ ≥ 0`. -/
def objective (σ θ : ℝ) (batch : I → B) (Z : I → V) (Y : K → V) (R : K → I → ℝ) : ℝ :=
  (∑ i, ∑ k, R k i * ‖Z i - Y k‖ ^ 2) + σ * (∑ i, ∑ k, R k i * log (R k i)) +
    σ * θ * diversity batch R

omit [InnerProductSpace ℝ V] in
/-- Turning on diversity adds exactly `σθ` times the count-scale dependence. This difference is
nonnegative at nonnegative weights and is strictly positive for dependent tables at positive
weights. The factor is not divided by the sample size. -/
theorem objective_sub_noDiversity (σ θ : ℝ) (batch : I → B) (Z : I → V) (Y : K → V)
    (R : K → I → ℝ) : objective σ θ batch Z Y R - objective σ 0 batch Z Y R =
      σ * θ * diversity batch R := by
  simp [objective]

/-- On the unit sphere squared distance is *twice* the cosine distance. -/
theorem norm_sub_sq_of_unit {z y : V} (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) :
    ‖z - y‖ ^ 2 = 2 * (1 - ⟪y, z⟫) := by
  rw [norm_sub_sq_real, hz, hy, real_inner_comm y z]
  ring

/-- Equation (4) as a sum of column objectives. Here the counts are computed from the full `R`. -/
theorem objective_eq_sum_cells (σ θ : ℝ) (batch : I → B) {Z : I → V} {Y : K → V}
    {R : K → I → ℝ} (h : Feasible Z Y R) :
    objective σ θ batch Z Y R = ∑ i, cellObjective σ
      (frozenCost σ θ (Z i) Y (observed batch R (batch i)) (expected batch R (batch i)))
      (fun k => R k i) := by
  simp only [objective, diversity_eq_sum_cells, cellObjective, frozenCost, mul_sum,
    ← sum_add_distrib, norm_sub_sq_of_unit (h.norm_cell _) (h.norm_centroid _)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

/-- Boltzmann update: normalize the positive weights `exp (-c k / σ)` over clusters. -/
def assignment (σ : ℝ) (c : K → ℝ) : K → ℝ :=
  Real.softmax (fun k => -c k / σ)

/-- The normalized update is strictly positive and sums to one. -/
theorem assignment_feasible [Nonempty K] (σ : ℝ) (c : K → ℝ) :
    (∀ k, 0 < assignment σ c k) ∧ ∑ k, assignment σ c k = 1 :=
  ⟨Real.softmax_pos _, Real.sum_softmax _⟩

private theorem cellObjective_partition [Nonempty K] {σ : ℝ} (hσ : 0 < σ) (c p : K → ℝ)
    (hp : ∑ k, p k = 1) : cellObjective σ c p =
      σ * (∑ k, p k * log (p k / assignment σ c k)) - σ * log (∑ k, exp (-c k / σ)) := by
  let A := ∑ k, exp (-c k / σ)
  have hlog k : log (assignment σ c k) = -c k / σ - log A :=
    Real.log_softmax (fun j => -c j / σ) k
  have hterm k : p k * c k + σ * (p k * log (p k)) =
      σ * (p k * log (p k / assignment σ c k)) - p k * (σ * log A) := by
    by_cases hk : p k = 0
    · simp [hk]
    · rw [log_div hk ((assignment_feasible σ c).1 k).ne', hlog]
      field_simp
      ring
  simp only [cellObjective, hterm, sum_sub_distrib, ← mul_sum, ← sum_mul, hp, one_mul, A]

/-- An algebraic identity for any column `p` summing to one. If `p` is nonnegative as in
`assignment_minimizes`, the excess is `σ` times the nonnegative KL divergence, including at
simplex boundary points. -/
theorem cellObjective_gap [Nonempty K] {σ : ℝ} (hσ : 0 < σ) (c p : K → ℝ)
    (hp : ∑ k, p k = 1) : cellObjective σ c p - cellObjective σ c (assignment σ c) =
      σ * ∑ k, p k * log (p k / assignment σ c k) := by
  obtain ⟨hq, hsum⟩ := assignment_feasible σ c
  rw [cellObjective_partition hσ c p hp, cellObjective_partition hσ c _ hsum]
  simp [div_self (hq _).ne']

/-- The Boltzmann column uniquely minimizes linear cost plus negative entropy over the entire
closed simplex. With `c = frozenCost σ θ z Y o e` this is the Harmony per-cell subproblem. -/
theorem assignment_minimizes [Nonempty K] {σ : ℝ} (hσ : 0 < σ) (c p : K → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k, p k = 1) :
    cellObjective σ c (assignment σ c) ≤ cellObjective σ c p ∧
      (cellObjective σ c p = cellObjective σ c (assignment σ c) ↔ p = assignment σ c) := by
  obtain ⟨hq, hqsum⟩ := assignment_feasible σ c
  obtain ⟨hn, he⟩ := finite_gibbs p (assignment σ c) hp (fun k => (hq k).le)
    (fun k h => ((hq k).ne' h).elim) (hsum.trans hqsum.symm)
  have gap := cellObjective_gap hσ c p hsum
  refine ⟨sub_nonneg.mp (gap ▸ mul_nonneg hσ.le hn), fun h => ?_, fun h => h ▸ rfl⟩
  have hz := (mul_eq_zero.mp (gap.symm.trans (sub_eq_zero.mpr h))).resolve_left hσ.ne'
  exact funext (he.mp hz)

/-- The closed-form assignment for one selected batch row: a Boltzmann distance weight times
`(E / O) ^ θ`, normalized over clusters. A one-hot covariate selects exactly this factor. -/
theorem assignment_frozen_eq {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) (z : V) (Y : K → V)
    {o e : K → ℝ} (ho : ∀ k, 0 < o k) (he : ∀ k, 0 < e k) (k : K) :
    assignment σ (frozenCost σ θ z Y o e) k =
      (exp (-(2 * (1 - ⟪Y k, z⟫)) / σ) * (e k / o k) ^ θ) /
        ∑ j, exp (-(2 * (1 - ⟪Y j, z⟫)) / σ) * (e j / o j) ^ θ := by
  have hw j : exp (-frozenCost σ θ z Y o e j / σ) =
      exp (-(2 * (1 - ⟪Y j, z⟫)) / σ) * (e j / o j) ^ θ := by
    rw [Real.rpow_def_of_pos (div_pos (he j) (ho j)), ← exp_add, log_div (he j).ne' (ho j).ne',
      frozenCost, log_div (ho j).ne' (he j).ne']
    congr 1
    field_simp
    ring
  simp only [assignment, Real.softmax, hw]

open Filter Topology

/-- With costs held fixed, infinite temperature gives the uniform distribution on all clusters. -/
theorem assignment_tendsto_atTop [Nonempty K] (c : K → ℝ) (k : K) :
    Tendsto (fun σ => assignment σ c k) atTop (𝓝 (Fintype.card K : ℝ)⁻¹) := by
  have hw (j : K) : Tendsto (fun σ : ℝ => exp (-c j / σ)) atTop (𝓝 1) := by
    have hz : Tendsto (fun σ : ℝ => -c j / σ) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-c j)
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hz
  have hsum := tendsto_finsetSum univ (fun j _ => hw j)
  simpa [assignment, Real.softmax, Pi.div_def] using (hw k).div hsum (by simp)

/-- The full set of cost minimizers, not an arbitrary tie-breaking choice. -/
def minimizers (c : K → ℝ) : Finset K := univ.filter (fun j => ∀ l, c j ≤ c l)

/-- As temperature decreases to zero from above, fixed costs give equal mass to all minimizers
and zero mass to every other cluster. In particular, a unique minimizer receives mass one.
With `θ = 0` and fixed centroids these costs are precisely the squared distances (§2.1). -/
theorem assignment_tendsto_zero_right [Nonempty K] (c : K → ℝ) (k : K) :
    Tendsto (fun σ => assignment σ c k) (𝓝[>] (0 : ℝ))
      (𝓝 (if ∀ j, c k ≤ c j then ((minimizers c).card : ℝ)⁻¹ else 0)) := by
  classical
  obtain ⟨m, _, hm⟩ := exists_min_image univ c univ_nonempty
  have hmin j := hm j (mem_univ j)
  let w := fun (σ : ℝ) (j : K) => exp ((c m - c j) / σ)
  let a := fun j => if ∀ l, c j ≤ c l then (1 : ℝ) else 0
  have hw j : Tendsto (fun σ => w σ j) (𝓝[>] 0) (𝓝 (a j)) := by
    by_cases hj : ∀ l, c j ≤ c l
    · simp [w, a, hj, le_antisymm (hmin j) (hj m)]
    · have hlt : c m < c j := lt_of_le_of_ne (hmin j) fun h => hj (h ▸ hmin)
      have hn := tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (sub_neg.mpr hlt)
      simpa [w, a, hj, div_eq_mul_inv, Function.comp_def] using Real.tendsto_exp_atBot.comp hn
  have hcard : ∑ j, a j = ((minimizers c).card : ℝ) := by simp [a, sum_boole, minimizers]
  have hmSet : m ∈ minimizers c := mem_filter.mpr ⟨mem_univ m, hmin⟩
  have hpos : 0 < (minimizers c).card := card_pos.mpr ⟨m, hmSet⟩
  have hsum := tendsto_finsetSum univ (fun j _ => hw j)
  have hnz : ∑ j, a j ≠ 0 := hcard ▸ Nat.cast_ne_zero.mpr hpos.ne'
  have hlim := (hw k).div hsum hnz
  have shift (σ : ℝ) : assignment σ c k = w σ k / ∑ j, w σ j := by
    rw [assignment, ← Real.softmax_add_const (fun j => -c j / σ) (c m / σ)]
    have harg j : -c j / σ + c m / σ = (c m - c j) / σ := by ring
    simp only [Real.softmax, w, harg]
  simpa only [shift, Pi.div_def, hcard, a, ite_div, one_div, zero_div] using hlim

/-- For fixed assignments `r` to one cluster, its unnormalized centroid is the weighted sum. -/
def resultant (Z : I → V) (r : I → ℝ) : V := ∑ i, r i • Z i

/-- Distortion on the unit sphere is constant minus twice the pairing with the resultant. -/
theorem distortion_eq {Z : I → V} (hZ : ∀ i, ‖Z i‖ = 1) (r : I → ℝ) {y : V}
    (hy : ‖y‖ = 1) : ∑ i, r i * ‖Z i - y‖ ^ 2 =
      2 * (∑ i, r i) - 2 * ⟪y, resultant Z r⟫ := by
  simp only [resultant, inner_sum, real_inner_smul_right, norm_sub_sq_of_unit (hZ _) hy,
    mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Spherical centroid step: the normalized nonzero resultant is feasible and attains the
Cauchy–Schwarz upper bound for every competing unit vector. -/
theorem centroid_maximizes (Z : I → V) (r : I → ℝ) (hv : resultant Z r ≠ 0) :
    ‖NormedSpace.normalize (resultant Z r)‖ = 1 ∧ ∀ y : V, ‖y‖ = 1 →
      ⟪y, resultant Z r⟫ ≤ ⟪NormedSpace.normalize (resultant Z r), resultant Z r⟫ := by
  refine ⟨NormedSpace.norm_normalize hv, fun y hy => ?_⟩
  calc ⟪y, resultant Z r⟫ ≤ ‖y‖ * ‖resultant Z r‖ := real_inner_le_norm _ _
    _ = ⟪NormedSpace.normalize (resultant Z r), resultant Z r⟫ := by
      rw [hy, one_mul, NormedSpace.normalize, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp

/-- The spherical update minimizes the actual weighted squared distances when the resultant
is nonzero; when it vanishes, `distortion_eq` gives the same distortion for every unit vector. -/
theorem centroid_minimizes {Z : I → V} (hZ : ∀ i, ‖Z i‖ = 1) (r : I → ℝ)
    (hv : resultant Z r ≠ 0) {y : V} (hy : ‖y‖ = 1) :
    ∑ i, r i * ‖Z i - NormedSpace.normalize (resultant Z r)‖ ^ 2 ≤
      ∑ i, r i * ‖Z i - y‖ ^ 2 := by
  obtain ⟨hunit, hmax⟩ := centroid_maximizes Z r hv
  rw [distortion_eq hZ r hunit, distortion_eq hZ r hy]
  linarith [hmax y hy]

end MathlibExt.Analysis.Optimization.MaxDiversitySoftClustering
