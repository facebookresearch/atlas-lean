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
    simp [Matrix.mul_apply, patchAllocation, classTotals, blockDiagonal_apply, vecMulVec_apply, h]

/-- On a nonempty finite patch space, a primitive column-stochastic migration matrix has a
strictly positive, normalized stationary profile `v`, and its powers tend to `v 1ᵀ`.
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
  refine ⟨v, stationary_pos ht hv hsum hstat, hsum, by simpa using hstat, ?_⟩
  apply tendsto_pi_nhds.mpr
  intro a
  apply tendsto_pi_nhds.mpr
  intro b
  simpa only [← transpose_pow, transpose_apply, vecMulVec_apply, Pi.one_apply, mul_one] using
    tendsto_pow_apply hr ht hv hsum hstat b a

/-- With finite classes and nonempty finite patches, if every class migration matrix is
primitive and column-stochastic, there are positive normalized stationary class profiles.
For any real demographic matrix `D`, the classical projection `D Pᵏ` for block migration `P`
converges to `(D V) G`. The complete block limit itself need not have rank one.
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
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, App. B, (24)–(27). -/
theorem aggregate_step {N Q : Type*} [Fintype N] [Fintype Q] (D : Matrix N Q ℝ)
    (G : Matrix Q N ℝ) (x : N → ℝ) : G *ᵥ ((D * G) *ᵥ x) = (G * D) *ᵥ (G *ᵥ x) := by
  simp only [mulVec_mulVec, Matrix.mul_assoc]

private theorem intertwine {E N Q : Type*} [Fintype N] [Fintype Q] [DecidableEq N]
    [DecidableEq Q] (D : E → Matrix N Q ℝ) (G : Matrix Q N ℝ) (w : List E) :
    G * (w.map fun e => D e * G).prod = (w.map fun e => G * D e).prod * G := by
  induction w with
  | nil => simp
  | cons e w ih => simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc G (D e),
      Matrix.mul_assoc (G * D e), ih]

private theorem product_limit {E N : Type*} [Fintype N] [DecidableEq N]
    (H : ℕ → E → Matrix N N ℝ) (B : E → Matrix N N ℝ)
    (h : ∀ e, Tendsto (fun k => H k e) atTop (𝓝 (B e))) (w : List E) :
    Tendsto (fun k => (w.map (H k)).prod) atTop (𝓝 ((w.map B).prod)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons e w ih => exact (h e).mul ih

/-- For finite full and aggregated state spaces, suppose each one-step projection `Hₖ,η`
converges to `Dη G`, with the same `G` in all environments. For every fixed finite word of
environments (latest first), the aggregated full product converges to the product of the
reduced matrices `G Dη` followed on the right by `G`. The empty word is included.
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

/-- On finite state spaces with finitely many environments, let nonnegative `Dη` have a
positive entry in each row and nonnegative `G` a positive entry in each column. Suppose
`Hₖ,η → Dη G` and every reduced word of length `g` is positive. Then all auxiliary words of
length `g+1` are positive and, uniformly for large `k`, so are all full words of that length.
No probabilistic assumption is needed for this deterministic part of the reduction.
Sources: Sanz and Bravo de la Parra, *Ecological Modelling* 418 (2020), 108829, App. B, Prop. 2. -/
theorem eventually_positive_products {E N Q : Type*} [Finite E] [Fintype N] [Fintype Q]
    [DecidableEq N] [DecidableEq Q] (H : ℕ → E → Matrix N N ℝ) (D : E → Matrix N Q ℝ)
    (G : Matrix Q N ℝ) (h : ∀ e, Tendsto (fun k => H k e) atTop (𝓝 (D e * G)))
    (hD : ∀ e i a, 0 ≤ D e i a) (hG : ∀ a j, 0 ≤ G a j)
    (hr : ∀ e i, ∃ a, 0 < D e i a) (hc : ∀ j, ∃ a, 0 < G a j)
    {g : ℕ} (hg : PositiveProducts (fun e => G * D e) g) :
    PositiveProducts (fun e => D e * G) (g + 1) ∧ ∀ᶠ k in atTop, PositiveProducts (H k) (g + 1) := by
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
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hl i) j).eventually_gt_const (aux w i j)

end Domains.Biology.FastMigration
