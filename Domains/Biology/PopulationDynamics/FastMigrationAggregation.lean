/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Topology.Instances.Matrix
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import MathlibExt.Probability.StationaryDistributionDerivative
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

/-!
# Fast migration and aggregation of a structured population

Columns are source patches. We index the full state by `(patch, class)`, so that Mathlib's
`Matrix.blockDiagonal` represents independent migration within each class. A list indexing a
matrix product is written most recent environment first: the rightmost factor acts first.
-/

@[expose] public section

namespace Domains.Biology.FastMigration

open Filter Matrix Topology
open MathlibExt.Probability.FiniteMarkovChainConvergence

/-- The class-total matrix `G`: its entry in row `i`, column `(a,j)` is one if `i = j`,
zero otherwise. The patch and class types are arbitrary, with decidable equality of classes.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2. -/
def classTotals (A C : Type*) [DecidableEq C] : Matrix C (A × C) ℝ :=
  of fun i p => if i = p.2 then 1 else 0

/-- The patch-allocation matrix `V` for a family `v` of real patch profiles: the column for
class `i` is `v i` on that class and zero on other classes. No normalization is required.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2. -/
def patchAllocation {A C : Type*} [DecidableEq C] (v : C → A → ℝ) : Matrix (A × C) C ℝ :=
  of fun p i => if p.2 = i then v i p.1 else 0

/-- For arbitrary finite patch and class types and any real population vector `x`, applying
`G` sums exactly the patch coordinates belonging to the requested class.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2, (3). -/
theorem classTotals_mulVec {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (x : A × C → ℝ) (i : C) : (classTotals A C *ᵥ x) i = ∑ a, x (a, i) := by
  simp [Matrix.mulVec, dotProduct, classTotals, Fintype.sum_prod_type]

/-- With finitely many classes and any real patch profiles, `VG` has diagonal blocks `vᵢ 1ᵀ`.
There is no movement between classes. No positivity or normalization is needed for the identity.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2. -/
theorem allocation_mul_totals {A C : Type*} [Fintype C] [DecidableEq C] (v : C → A → ℝ) :
    patchAllocation v * classTotals A C = blockDiagonal (fun i => vecMulVec (v i) (1 : A → ℝ)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : i = j <;>
    simp [Matrix.mul_apply, patchAllocation, classTotals, blockDiagonal_apply, h]

/-- The full migration powers tend to `v 1ᵀ` for a strictly positive normalized stationary `v`.
The patch space is finite and nonempty, with decidable equality.
The migration matrix is column-stochastic: entries are nonnegative and each column sums to one.
It is primitive: some positive power has strictly positive entries everywhere.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2. -/
theorem exists_migration_profile {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {P : Matrix A A ℝ} (hP : P ∈ colStochastic ℝ A) (hp : P.IsPrimitive) :
    ∃ v : A → ℝ, (∀ a, 0 < v a) ∧ ∑ a, v a = 1 ∧ P *ᵥ v = v ∧
      Tendsto (fun k : ℕ => P ^ k) atTop (𝓝 (vecMulVec v (1 : A → ℝ))) := by
  have hr := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  obtain ⟨n, hn, hpos⟩ := hp.exists_pos_pow
  have ht : Pᵀ.IsPrimitive := ⟨fun a b => hp.nonneg b a, n, hn, fun a b => by
    simpa only [← transpose_pow, transpose_apply] using hpos b a⟩
  obtain ⟨v, hv, hsum, hstat⟩ := exists_stationary hr
  refine ⟨v, stationary_pos ht hv hsum hstat, hsum, ?_, ?_⟩
  · simpa only [vecMul_transpose] using hstat
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  simpa only [← transpose_pow, transpose_apply, vecMulVec_apply, Pi.one_apply, mul_one] using
    tendsto_pow_apply hr ht hv hsum hstat b a

/-- There are positive normalized stationary class profiles `vᵢ`. For any real demographic
matrix `D`, the classical projection `D Pᵏ` for block migration `P` converges to `(D V) G`.
The class and patch spaces are finite with decidable equality; the patch space is nonempty.
Every class migration matrix is column-stochastic.
Every class migration matrix is primitive. The complete block limit need not have rank one.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2, (1)–(3). -/
theorem classical_projection_limit {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype C] [DecidableEq C] (P : C → Matrix A A ℝ)
    (hP : ∀ i, P i ∈ colStochastic ℝ A) (hp : ∀ i, (P i).IsPrimitive) :
    ∃ v : C → A → ℝ, (∀ i, (∀ a, 0 < v i a) ∧ ∑ a, v i a = 1 ∧ P i *ᵥ v i = v i) ∧
      ∀ D : Matrix (A × C) (A × C) ℝ, Tendsto (fun k : ℕ => D * blockDiagonal P ^ k) atTop
        (𝓝 ((D * patchAllocation v) * classTotals A C)) := by
  choose v hv hs he hl using fun i => exists_migration_profile (hP i) (hp i)
  refine ⟨v, fun i => ⟨hv i, hs i, he i⟩, fun D => ?_⟩
  rw [Matrix.mul_assoc, allocation_mul_totals]
  apply Filter.Tendsto.const_mul
  apply tendsto_pi_nhds.mpr
  rintro ⟨a, i⟩
  apply tendsto_pi_nhds.mpr
  rintro ⟨b, j⟩
  by_cases hij : i = j
  · subst j
    simpa only [← blockDiagonal_pow, blockDiagonal_apply_eq, Pi.pow_apply] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hl i) a) b)
  · simp only [← blockDiagonal_pow, blockDiagonal_apply_ne _ _ _ hij]
    exact tendsto_const_nhds

/-- For any finite full and reduced state spaces, real factors `D` and `G`, and initial state
`x`, aggregating one auxiliary step `DGx` gives the reduced demographic step `(GD)(Gx)`.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829,
App. B, (24)–(27). -/
theorem aggregate_step {N Q : Type*} [Fintype N] [Fintype Q] (D : Matrix N Q ℝ)
    (G : Matrix Q N ℝ) (x : N → ℝ) : G *ᵥ ((D * G) *ᵥ x) = (G * D) *ᵥ (G *ᵥ x) := by
  simp only [mulVec_mulVec, Matrix.mul_assoc]

private theorem intertwine {E N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N]
    [DecidableEq Q] (D : E → Matrix N Q ℝ) (G : Matrix Q N ℝ) (w : List E) :
    G * (w.map fun e => D e * G).prod = (w.map fun e => G * D e).prod * G := by
  induction w with
  | nil => simp
  | cons e w ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
    rw [ih]

private theorem product_limit {E N : Type*} [Fintype N] [DecidableEq N]
    (H : ℕ → E → Matrix N N ℝ) (B : E → Matrix N N ℝ)
    (h : ∀ e, Tendsto (fun k => H k e) atTop (𝓝 (B e))) (w : List E) :
    Tendsto (fun k => (w.map (H k)).prod) atTop (𝓝 ((w.map B).prod)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons e w ih => exact (h e).mul ih

/-- For a nonempty environment word, the full product converges to the final lifting matrix
`Dη` times the reduced product over the preceding word times the initial aggregation `G`.
The full and reduced state spaces are finite with decidable equality.
In every environment `e`, `Hₖ,e → De G` for the same aggregation matrix `G`.
The preceding word is fixed, in latest-first order, and may be empty.
Sources: derived here from Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020),
108829, App. B, (23)–(27), by continuity of finite products. -/
theorem finite_horizon_projection {E N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N]
    [DecidableEq Q] (H : ℕ → E → Matrix N N ℝ) (D : E → Matrix N Q ℝ) (G : Matrix Q N ℝ)
    (h : ∀ e, Tendsto (fun k => H k e) atTop (𝓝 (D e * G))) (η : E) (w : List E) :
    Tendsto (fun k => ((η :: w).map (H k)).prod) atTop
      (𝓝 ((D η * (w.map fun e => G * D e).prod) * G)) := by
  rw [Matrix.mul_assoc, ← intertwine D G w, ← Matrix.mul_assoc]
  exact (h η).mul (product_limit H _ h w)

/-- The aggregated full product converges to the product of the reduced matrices `G Dη`
followed on the right by `G`.
The full and reduced state spaces are finite with decidable equality.
In every environment `η`, `Hₖ,η → Dη G` for the same aggregation matrix `G`.
The word of environments is fixed, latest first, and may be empty.
Sources: derived here from Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020),
108829, App. B, (23)–(27), by continuity of finite products. -/
theorem finite_horizon_aggregation {E N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N]
    [DecidableEq Q] (H : ℕ → E → Matrix N N ℝ) (D : E → Matrix N Q ℝ) (G : Matrix Q N ℝ)
    (h : ∀ e, Tendsto (fun k => H k e) atTop (𝓝 (D e * G))) (w : List E) :
    Tendsto (fun k => G * (w.map (H k)).prod) atTop (𝓝 ((w.map fun e => G * D e).prod * G)) := by
  rw [← intertwine D G w]
  exact ((continuous_const.matrix_mul continuous_id).tendsto _).comp (product_limit H _ h w)

/-- A finite-dimensional family has the positive-product property of span `g` when every
word of exactly `g` environments gives an entrywise strictly positive product, repetitions
allowed. The predicate alone allows `g = 0`; ergodicity requires a strictly positive span.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, App. A, Thm. 1. -/
def PositiveProducts {E N : Type*} [Fintype N] [DecidableEq N]
    (B : E → Matrix N N ℝ) (g : ℕ) : Prop :=
  ∀ (w : Fin g → E) (i j : N), 0 < ((List.ofFn w).map B).prod i j

private theorem positive_sandwich {N Q : Type*} [Fintype Q] (D : Matrix N Q ℝ)
    (M : Matrix Q Q ℝ) (G : Matrix Q N ℝ) (hD : ∀ i j, 0 ≤ D i j) (hG : ∀ i j, 0 ≤ G i j)
    (hr : ∀ i, ∃ a, 0 < D i a) (hc : ∀ j, ∃ b, 0 < G b j) (hm : ∀ a b, 0 < M a b)
    (i j : N) : 0 < (D * M * G) i j := by
  obtain ⟨a, ha⟩ := hr i
  obtain ⟨b, hb⟩ := hc j
  have hd : ∀ c, 0 ≤ (D * M) i c := fun c =>
    Finset.sum_nonneg fun u _ => mul_nonneg (hD i u) (hm u c).le
  have hp : 0 < (D * M) i b := (mul_pos ha (hm a b)).trans_le
    (Finset.single_le_sum (f := fun u => D i u * M u b)
      (fun u _ => mul_nonneg (hD i u) (hm u b).le) (Finset.mem_univ a))
  exact (mul_pos hp hb).trans_le (Finset.single_le_sum (f := fun u => (D * M) i u * G u j)
    (fun u _ => mul_nonneg (hd u) (hG u j)) (Finset.mem_univ b))

/-- Every auxiliary word of length `g+1` is positive. Uniformly for large `k`, so is every
full word of that length. This conclusion is deterministic.
The full and reduced state spaces are finite with decidable equality.
There are finitely many environments.
In every environment `η`, `Hₖ,η → Dη G` for the same matrix `G`.
Each `Dη` and `G` are entrywise nonnegative.
Each row of each `Dη` contains a positive entry.
Each column of `G` contains a positive entry.
Every reduced word of length `g` is strictly positive.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, App. B, Prop. 2. -/
theorem eventually_positive_products {E N Q : Type*} [Finite E] [Fintype N] [Fintype Q]
    [DecidableEq N] [DecidableEq Q] (H : ℕ → E → Matrix N N ℝ) (D : E → Matrix N Q ℝ)
    (G : Matrix Q N ℝ) (h : ∀ e, Tendsto (fun k => H k e) atTop (𝓝 (D e * G)))
    (hD : ∀ e i a, 0 ≤ D e i a) (hG : ∀ a j, 0 ≤ G a j)
    (hr : ∀ e i, ∃ a, 0 < D e i a) (hc : ∀ j, ∃ a, 0 < G a j)
    {g : ℕ} (hg : PositiveProducts (fun e => G * D e) g) :
    PositiveProducts (fun e => D e * G) (g + 1) ∧
      ∀ᶠ k in atTop, PositiveProducts (H k) (g + 1) := by
  have aux : PositiveProducts (fun e => D e * G) (g + 1) := by
    intro w i j
    rw [List.ofFn_succ, List.map_cons, List.prod_cons, Matrix.mul_assoc, intertwine,
      ← Matrix.mul_assoc]
    exact positive_sandwich _ _ _ (hD _) hG (hr _) hc (hg _) i j
  refine ⟨aux, ?_⟩
  unfold PositiveProducts
  simp only [Filter.eventually_all]
  intro w i j
  have hl := product_limit H _ h (List.ofFn w)
  exact tendsto_const_nhds.eventually_lt (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl i) j)
    (aux w i j)

-- A fixed mixing block is enough even when the transition varies with the power.
private theorem varying_migration {A : Type*} [Fintype A] [DecidableEq A]
    (Q : ℕ → Matrix A A ℝ) (R : Matrix A A ℝ) (v : A → ℝ)
    (hQ : ∀ k, Q k ∈ rowStochastic ℝ A) (hQR : Tendsto Q atTop (𝓝 R))
    (hmix : ∀ i j, Tendsto (fun k : ℕ => (R ^ k) i j) atTop (𝓝 (v j))) (i j : A) :
    Tendsto (fun k => (Q k ^ k) i j) atTop (𝓝 (v j)) := by
  apply tendsto_order_unbounded (exists_gt _) (exists_lt _)
  intro l u hl hu
  obtain ⟨l', hll, hl'⟩ := exists_between hl
  obtain ⟨u', hu', huu⟩ := exists_between hu
  have hblock : ∀ᶠ m in atTop, ∀ b, l' < (R ^ m) b j ∧ (R ^ m) b j < u' :=
    Filter.eventually_all.mpr fun b =>
      (tendsto_const_nhds.eventually_lt (hmix b j) hl').and
        ((hmix b j).eventually_lt tendsto_const_nhds hu')
  obtain ⟨m, hm⟩ := hblock.exists
  have hp (b : A) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hQR.pow m) b) j
  have hh : ∀ᶠ k in atTop, ∀ b, l' < (Q k ^ m) b j ∧ (Q k ^ m) b j < u' :=
    Filter.eventually_all.mpr fun b =>
      (tendsto_const_nhds.eventually_lt (hp b) (hm b).1).and
        ((hp b).eventually_lt tendsto_const_nhds (hm b).2)
  filter_upwards [hh, eventually_ge_atTop m] with k hk hkm
  let M := Q k ^ (k - m)
  have hM : M ∈ rowStochastic ℝ A := pow_mem (hQ k) _
  have havg (c : ℝ) : ∑ b, M i b * c = c := by
    rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hM, one_mul]
  have he : Q k ^ k = M * Q k ^ m := by simp only [M, ← pow_add, Nat.sub_add_cancel hkm]
  rw [he, Matrix.mul_apply]
  exact ⟨hll.trans_le ((havg l').symm.le.trans (Finset.sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hk b).1.le (nonneg_of_mem_rowStochastic hM))),
    ((Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hk b).2.le
      (nonneg_of_mem_rowStochastic hM)).trans (havg u').le).trans_lt huu⟩

private theorem pow_mono_entries {A : Type*} [Fintype A] [DecidableEq A]
    {B C : Matrix A A ℝ} (hB : ∀ i j, 0 ≤ B i j) (h : ∀ i j, B i j ≤ C i j) (k : ℕ) :
    ∀ i j, (B ^ k) i j ≤ (C ^ k) i j := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.sum_le_sum fun b _ => mul_le_mul (ih i b) (h b j) (hB b j)
      ((pow_apply_nonneg hB k i b).trans (ih i b))

private theorem tilt_pow {A : Type*} [Fintype A] [DecidableEq A]
    {B C : Matrix A A ℝ} (f : A → ℝ) (h : ∀ i j, B i j = C i j * Real.exp (f i - f j))
    (k : ℕ) : ∀ i j, (B ^ k) i j = (C ^ k) i j * Real.exp (f i - f j) := by
  induction k with
  | zero => intro i j; by_cases hi : i = j <;> simp [hi]
  | succ k ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    rw [ih i b, h b j, mul_mul_mul_comm, ← Real.exp_add]
    congr 2
    ring

private theorem finite_selector {A : Type*} [Finite A] (f : A → ℕ → ℝ) (s : ℕ → A) {c : ℝ}
    (h : ∀ a, Tendsto (f a) atTop (𝓝 c)) : Tendsto (fun k => f (s k) k) atTop (𝓝 c) := by
  intro U hU
  have he : ∀ᶠ k in atTop, ∀ a, f a k ∈ U := Filter.eventually_all.mpr fun a => h a hU
  exact he.mono fun k hk => hk (s k)

-- The row normalizers of a conjugated survival step contribute one common exponential factor.
private theorem row_normalized_limit {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    (C : ℕ → Matrix A A ℝ) (R : Matrix A A ℝ) (v : A → ℝ) (c : ℝ)
    (hC : ∀ k i j, 0 ≤ C k i j) (hCR : Tendsto C atTop (𝓝 R))
    (s : ℕ → A → ℝ) (hs : ∀ k i, ∑ j, C k i j = s k i)
    (hs0 : ∀ k i, 0 < s k i) (hs1 : ∀ i, Tendsto (fun k => s k i) atTop (𝓝 1))
    (hsc : ∀ i, Tendsto (fun k => s k i ^ k) atTop (𝓝 c))
    (hmix : ∀ i j, Tendsto (fun k : ℕ => (R ^ k) i j) atTop (𝓝 (v j))) (i j : A) :
    Tendsto (fun k => (C k ^ k) i j) atTop (𝓝 (c * v j)) := by
  let Q (k : ℕ) : Matrix A A ℝ := of fun a b => C k a b / s k a
  have hQ (k) : Q k ∈ rowStochastic ℝ A := mem_rowStochastic_iff_sum.mpr
    ⟨fun a b => div_nonneg (hC k a b) (hs0 k a).le, fun a => by
      simp only [Q, of_apply, ← Finset.sum_div, hs, div_self (hs0 k a).ne']⟩
  have hq : Tendsto Q atTop (𝓝 R) := tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => by
    simpa only [Q, of_apply, Pi.div_def, div_one] using
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hCR a) b).div (hs1 a) one_ne_zero
  have hqk := varying_migration Q R v hQ hq hmix i j
  choose lo _ hlo using fun k => Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty (s k)
  choose hi _ hhi using fun k => Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty (s k)
  have bounds (k a) : s k (lo k) ≤ s k a ∧ s k a ≤ s k (hi k) := by
    rw [← hlo, ← hhi]
    exact ⟨Finset.inf'_le _ (Finset.mem_univ a), Finset.le_sup' _ (Finset.mem_univ a)⟩
  have eqrow (k a b) : s k a * Q k a b = C k a b := by
    change s k a * (C k a b / s k a) = _
    field_simp [(hs0 k a).ne']
  have q0 (k a b) : 0 ≤ Q k a b := nonneg_of_mem_rowStochastic (hQ k)
  have hlow (k a b) : (s k (lo k) • Q k) a b ≤ C k a b := by
    rw [← eqrow k a b]
    exact mul_le_mul_of_nonneg_right (bounds k a).1 (q0 k a b)
  have hhigh (k a b) : C k a b ≤ (s k (hi k) • Q k) a b := by
    rw [← eqrow k a b]
    exact mul_le_mul_of_nonneg_right (bounds k a).2 (q0 k a b)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ((finite_selector _ lo hsc).mul hqk)
    ((finite_selector _ hi hsc).mul hqk)
  · intro k
    simpa only [smul_pow, Matrix.smul_apply, smul_eq_mul] using
      pow_mono_entries (B := s k (lo k) • Q k)
        (fun a b => mul_nonneg (hs0 k (lo k)).le (q0 k a b)) (hlow k) k i j
  · intro k
    simpa only [smul_pow, Matrix.smul_apply, smul_eq_mul] using
      pow_mono_entries (hC k) (hhigh k) k i j

/-- After `k` migrations with survival `sᵢ^(1/k)` in the arrival patch, the limiting matrix
is `exp(∑ᵢ vᵢ log sᵢ) v 1ᵀ`. The multiplier is the weighted *geometric* mean of the rates.
The patch space is finite and nonempty with decidable equality.
The migration matrix `P` is column-stochastic.
The migration matrix `P` is primitive.
The profile `v` is entrywise nonnegative, has sum one, and satisfies `P v = v`.
Each patch survival `sᵢ` is strictly positive.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2, (4),
using Nguyen-Huu et al., *J. Difference Equ. Appl.* 17 (2011), 621–635, Theorem A.1. -/
theorem rescaled_migration_limit {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {P : Matrix A A ℝ} (hP : P ∈ colStochastic ℝ A) (hp : P.IsPrimitive)
    {v : A → ℝ} (hv : ∀ i, 0 ≤ v i) (hsum : ∑ i, v i = 1) (hstat : P *ᵥ v = v)
    (s : A → ℝ) (hs : ∀ i, 0 < s i) :
    Tendsto (fun k : ℕ => (diagonal (fun i => s i ^ (k : ℝ)⁻¹) * P) ^ k) atTop
      (𝓝 (Real.exp (∑ i, v i * Real.log (s i)) • vecMulVec v (1 : A → ℝ))) := by
  let R := Pᵀ
  let w i := Real.log (s i)
  let a := v ⬝ᵥ w
  have hr : R ∈ rowStochastic ℝ A := transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP
  have hvR : v ᵥ* R = v := by simpa only [R, vecMul_transpose] using hstat
  obtain ⟨n, hn, hpos⟩ := hp.exists_pos_pow
  have hprim : R.IsPrimitive := ⟨fun i j => hp.nonneg j i, n, hn, fun i j => by
    simpa only [R, ← transpose_pow, transpose_apply] using hpos j i⟩
  have hcenter : v ⬝ᵥ (fun j => w j - a) = 0 := by
    simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    exact sub_self _
  obtain ⟨u, hu⟩ := MathlibExt.Probability.exists_sub_mulVec_eq hr ⟨hsum, hvR⟩
    (fun z _ hz he => (stationary_unique hr hprim hv hsum hvR hz he).symm) hcenter
  let h i := u i - w i
  let z i j := w j + h j - h i
  have hz (i) : ∑ j, R i j * z i j = a := by
    have hh := congrFun hu i
    change u i - (∑ j, R i j * u j) = w i - a at hh
    simp only [z, h, add_sub_cancel, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_row_of_mem_rowStochastic hr, one_mul]
    linarith
  let T (t : ℝ) : Matrix A A ℝ := of fun i j => R i j * Real.exp (t * z i j)
  let r (t : ℝ) (i : A) := ∑ j, T t i j
  have hT (t i j) : 0 ≤ T t i j :=
    mul_nonneg (nonneg_of_mem_rowStochastic hr) (Real.exp_pos _).le
  have hr0 (t i) : 0 < r t i := by
    have hex : ∃ j, 0 < R i j := by
      by_contra! hn
      have hh := Finset.sum_nonpos (s := Finset.univ) fun j _ => hn j
      rw [sum_row_of_mem_rowStochastic hr] at hh
      exact (not_le_of_gt zero_lt_one) hh
    obtain ⟨j, hj⟩ := hex
    exact (mul_pos hj (Real.exp_pos _)).trans_le
      (Finset.single_le_sum (f := fun j => T t i j) (fun j _ => hT t i j) (Finset.mem_univ j))
  have hzero (i) : r 0 i = 1 := by simp [r, T, sum_row_of_mem_rowStochastic hr]
  have dr (i) : HasDerivAt (fun t => r t i) a 0 := by
    rw [← hz i]
    apply HasDerivAt.fun_sum
    intro j _
    simpa [T] using (((hasDerivAt_id' (0 : ℝ)).mul_const (z i j)).exp.const_mul (R i j))
  let t (k : ℕ) := (k : ℝ)⁻¹
  have ht : Tendsto t atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have ht' : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  have hn (i) : Tendsto (fun k => r (t k) i ^ k) atTop (𝓝 (Real.exp a)) := by
    have hd := (dr i).log ((hr0 0 i).ne')
    have hh := hd.tendsto_slope_zero_right.comp ht'
    have hl : Tendsto (fun k : ℕ => (k : ℝ) * Real.log (r (t k) i)) atTop (𝓝 a) := by
      simpa only [Function.comp_def, zero_add, hzero, Real.log_one, sub_zero, smul_eq_mul,
        div_one, t, inv_inv] using hh
    simpa only [Function.comp_def, Real.exp_nat_mul, Real.exp_log (hr0 _ _)] using
      (Real.continuous_exp.tendsto _).comp hl
  have hTR : Tendsto (fun k => T (t k)) atTop (𝓝 R) := tendsto_pi_nhds.mpr fun i =>
    tendsto_pi_nhds.mpr fun j => by
      simpa only [T, of_apply, Function.comp_def, zero_mul, Real.exp_zero, mul_one] using
        (((Real.continuous_exp.tendsto _).comp (ht.mul_const (z i j))).const_mul (R i j))
  have hlim := row_normalized_limit (fun k => T (t k)) R v (Real.exp a) (fun k => hT (t k)) hTR
    (fun k => r (t k)) (fun _ _ => rfl) (fun k => hr0 (t k))
    (fun i => by simpa only [Function.comp_def, hzero] using (dr i).continuousAt.tendsto.comp ht) hn
    (tendsto_pow_apply hr hprim hv hsum hvR)
  let B (k : ℕ) := (diagonal (fun i => s i ^ (k : ℝ)⁻¹) * P)ᵀ
  have hid (k i j) : B k i j = T (t k) i j * Real.exp (t k * h i - t k * h j) := by
    simp only [B, transpose_apply, diagonal_mul, Real.rpow_def_of_pos (hs j), T, of_apply, R,
      mul_assoc, ← Real.exp_add]
    rw [mul_comm (P j i)]
    congr 2
    dsimp [z, w, t]
    ring
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_pi_nhds.mpr
  intro i
  have he (k) := tilt_pow (fun i => t k * h i) (hid k) k i j
  have hfac := (Real.continuous_exp.tendsto _).comp ((ht.mul_const (h i)).sub (ht.mul_const (h j)))
  have hres := (hlim i j).mul hfac
  simpa only [Function.comp_def, ← he, B, ← transpose_pow, transpose_apply, zero_mul, sub_self,
    Real.exp_zero, mul_one, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.one_apply,
    a, dotProduct, w] using hres

/-- For `Sₖ` block diagonal with entries `sᵢₐ^(1/k)`, the complete projection `D (Sₖ P)ᵏ`
tends to `(D Ṽ) G`. Column `i` of `Ṽ` allocates `exp(∑ₐ vᵢₐ log sᵢₐ) vᵢ` within class `i`.
The class and patch spaces are finite with decidable equality; the patch space is nonempty.
Every class migration matrix is column-stochastic.
Every class migration matrix is primitive.
Each `vᵢ` is entrywise nonnegative, has sum one, and is stationary for its migration matrix.
Each class-by-patch survival is strictly positive.
The demographic matrix `D` is real; its entries need not be positive.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, §2.2, (2), (4). -/
theorem rescaled_projection_limit {A C : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype C] [DecidableEq C] (P : C → Matrix A A ℝ) (v s : C → A → ℝ)
    (hP : ∀ i, P i ∈ colStochastic ℝ A) (hp : ∀ i, (P i).IsPrimitive)
    (hv : ∀ i a, 0 ≤ v i a) (hn : ∀ i, ∑ a, v i a = 1) (he : ∀ i, P i *ᵥ v i = v i)
    (hs : ∀ i a, 0 < s i a) (D : Matrix (A × C) (A × C) ℝ) :
    let V := patchAllocation fun i => Real.exp (∑ a, v i a * Real.log (s i a)) • v i
    Tendsto (fun k : ℕ => D * (blockDiagonal (fun i => diagonal fun a => s i a ^ (k : ℝ)⁻¹) *
      blockDiagonal P) ^ k) atTop (𝓝 ((D * V) * classTotals A C)) := by
  dsimp only
  rw [Matrix.mul_assoc, allocation_mul_totals]
  apply Filter.Tendsto.const_mul
  apply tendsto_pi_nhds.mpr
  rintro ⟨a, i⟩
  apply tendsto_pi_nhds.mpr
  rintro ⟨b, j⟩
  by_cases hij : i = j
  · subst j
    have hl := rescaled_migration_limit (hP i) (hp i) (hv i) (hn i) (he i) (s i) (hs i)
    simpa only [← blockDiagonal_mul, ← blockDiagonal_pow, blockDiagonal_apply_eq, Pi.pow_apply,
      smul_vecMulVec] using (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl a) b)
  · simp only [← blockDiagonal_mul, ← blockDiagonal_pow, blockDiagonal_apply_ne _ _ _ hij]
    exact tendsto_const_nhds

/-- On finite patch and class spaces, let `dₐ` be any real demographic matrix acting in patch
`a`, and `vⱼ` any class-specific patch profile. Entry `(i,j)` of the reduced demographic
matrix `G D V` is the sum of `dₐ(i,j) vⱼ(a)` over patches, with the weight from the source
class `j`. This algebraic identity also applies to the survival-weighted profiles.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829,
§§2.1–2.2, (3)–(4). -/
theorem reduced_demography_apply {A C : Type*} [Fintype A] [Fintype C] [DecidableEq A]
    [DecidableEq C] (d : A → Matrix C C ℝ) (v : C → A → ℝ) (i j : C) :
    (classTotals A C * (blockDiagonal d).submatrix Prod.swap Prod.swap * patchAllocation v) i j =
      ∑ a, d a i j * v j a := by
  simp [Matrix.mul_apply, Matrix.submatrix_apply, blockDiagonal_apply, patchAllocation, classTotals,
    Fintype.sum_prod_type]

end Domains.Biology.FastMigration
