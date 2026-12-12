/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coordinate-weighted lasso

The loss uses half the residual sum of squares; the weights include the penalty multiplier.
A positive weight in every coordinate bounds each sublevel set, even for a singular design.
-/

@[expose] public section

namespace WeightedLasso

open Matrix Finset

variable {m p : Type*} [Fintype m] [Fintype p]

/-- For a finite real design `A`, response `y`, coordinate weights `c` and coefficients `x`,
the loss is half the sum of squared residuals plus `∑ j, c j * |x j|`. The formula includes
zero weights and empty index types; it is a lasso penalty when all weights are nonnegative.

Sources: Chen, Ren, Zhang and Zhang, *A Two-Stage Penalized Least Squares Method for Constructing
Large Systems of Structural Equations*, JMLR 19 (2018), §4.1, (8), in residualized coordinates. -/
noncomputable def loss (A : Matrix m p ℝ) (y : m → ℝ) (c x : p → ℝ) : ℝ :=
  (∑ i, (y i - (A *ᵥ x) i) ^ 2) / 2 + ∑ j, c j * |x j|

private theorem sq_gap (A : Matrix m p ℝ) (y : m → ℝ) (x z : p → ℝ) {a b : ℝ}
    (hab : a + b = 1) :
    (∑ i, (y i - (A *ᵥ (a • x + b • z)) i) ^ 2) +
        a * b * (∑ i, ((A *ᵥ x) i - (A *ᵥ z) i) ^ 2) =
      a * (∑ i, (y i - (A *ᵥ x) i) ^ 2) + b * (∑ i, (y i - (A *ᵥ z) i) ^ 2) := by
  have hb : b = 1 - a := by linarith
  subst b
  simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem penalty_le (c : p → ℝ) (hc : ∀ j, 0 ≤ c j) (x z : p → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∑ j, c j * |(a • x + b • z) j|) ≤
      a * (∑ j, c j * |x j|) + b * (∑ j, c j * |z j|) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  calc c i * |a * x i + b * z i| ≤ c i * (|a * x i| + |b * z i|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (hc i)
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]; ring

/-- For a finite real design and response and nonnegative coordinate weights, the
coordinate-weighted lasso loss is convex on the entire coefficient space.

Sources: Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1 after (8); derived here for any design. -/
theorem convexOn_loss (A : Matrix m p ℝ) (y : m → ℝ) {c : p → ℝ} (hc : ∀ j, 0 ≤ c j) :
    ConvexOn ℝ Set.univ (loss A y c) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab => ?_⟩
  have h := sq_gap A y x z hab
  have hp := penalty_le c hc x z ha hb
  have hg := mul_nonneg (mul_nonneg ha hb)
    (sum_nonneg fun (i : m) (_ : i ∈ univ) => sq_nonneg ((A *ᵥ x) i - (A *ᵥ z) i))
  simp only [loss, smul_eq_mul]
  linarith only [h, hp, hg]

/-- For a finite real design whose multiplication on coefficient vectors is injective, and any
response and nonnegative coordinate weights, the coordinate-weighted lasso is strictly convex.

Sources: derived here from the squared-residual identity for the loss in Chen, Ren, Zhang and
Zhang, JMLR 19 (2018), §4.1, (8). -/
theorem strictConvexOn_loss {A : Matrix m p ℝ} (hA : Function.Injective A.mulVec)
    (y : m → ℝ) {c : p → ℝ} (hc : ∀ j, 0 ≤ c j) : StrictConvexOn ℝ Set.univ (loss A y c) := by
  refine ⟨convex_univ, fun x _ z _ hxz a b ha hb hab => ?_⟩
  have h := sq_gap A y x z hab
  have hp := penalty_le c hc x z ha.le hb.le
  have hn (i : m) : 0 ≤ ((A *ᵥ x) i - (A *ᵥ z) i) ^ 2 := sq_nonneg _
  have hpos : 0 < ∑ i, ((A *ᵥ x) i - (A *ᵥ z) i) ^ 2 := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hn i) ?_
    intro hz
    apply hxz (hA (funext fun i => ?_))
    have ht := (sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp hz.symm i (mem_univ i)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ht)
  have hg := mul_pos (mul_pos ha hb) hpos
  simp only [loss, smul_eq_mul]
  linarith only [h, hp, hg]

/-- For a finite real design and response, strictly positive coordinate weights guarantee a
global minimizer of the weighted lasso, without a rank or nonempty-index hypothesis.

Sources: derived here by bounding a sublevel set of the loss in Chen, Ren, Zhang and Zhang,
JMLR 19 (2018), §4.1, (8). -/
theorem exists_minimizer (A : Matrix m p ℝ) (y : m → ℝ) {c : p → ℝ} (hc : ∀ j, 0 < c j) :
    ∃ x, IsMinOn (loss A y c) Set.univ x := by
  classical
  let f := loss A y c
  let R : p → ℝ := fun j => f 0 / c j
  have bound {x : p → ℝ} (hx : f x ≤ f 0) : x ∈ Set.Icc (-R) R := by
    have h (j : p) : |x j| ≤ R j := by
      apply (le_div_iff₀ (hc j)).mpr
      have hs := single_le_sum (f := fun i => c i * |x i|)
        (fun i _ => mul_nonneg (hc i).le (abs_nonneg _)) (mem_univ j)
      have hr : 0 ≤ ∑ i, (y i - (A *ᵥ x) i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      dsimp [f, loss] at hx
      change |x j| * c j ≤ loss A y c 0
      rw [mul_comm]
      exact (le_trans hs (le_add_of_nonneg_left (div_nonneg hr (by norm_num)))).trans hx
    exact ⟨fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩
  have hcont : Continuous f := by
    unfold f loss Matrix.mulVec dotProduct
    fun_prop
  obtain ⟨x, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, bound le_rfl⟩ hcont.continuousOn
  refine ⟨x, fun z _ => ?_⟩
  by_cases hz : f z ≤ f 0
  · exact hmin (bound hz)
  · exact (hmin (bound le_rfl)).trans (le_of_not_ge hz)

/-- For a finite real design, zero coordinate penalties and an exactly fitted response `A x₀`,
a coefficient minimizes the loss exactly when its fitted vector is `A x₀`. No rank is required.

Sources: derived here from Chen, Ren, Zhang and Zhang, JMLR 19 (2018), §4.1, (8), at zero penalty. -/
theorem isMinOn_zero_iff (A : Matrix m p ℝ) (x₀ x : p → ℝ) :
    IsMinOn (loss A (A *ᵥ x₀) 0) Set.univ x ↔ A *ᵥ x = A *ᵥ x₀ := by
  have h0 : loss A (A *ᵥ x₀) 0 x₀ = 0 := by simp [loss]
  have hn (z : p → ℝ) : 0 ≤ loss A (A *ᵥ x₀) 0 z := by
    simp only [loss, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  constructor
  · intro h
    have he := le_antisymm ((h (Set.mem_univ x₀)).trans_eq h0) (hn x)
    simp [loss] at he
    have hs : (∑ i, ((A *ᵥ x₀) i - (A *ᵥ x) i) ^ 2) = 0 := by linarith
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg ((A *ᵥ x₀) j - (A *ᵥ x) j)).mp
      hs i (mem_univ i)
    nlinarith only [hi]
  · intro hx z _
    simpa only [loss, hx, sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero, zero_div,
      Pi.zero_apply, zero_mul, add_zero] using hn z

end WeightedLasso
