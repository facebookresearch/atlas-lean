/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.MirrorDescent
import MathlibExt.Analysis.Convex.StrongConvexMinimizer
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Defs.Filter

/-!
# Follow the regularized leader

Regret bounds for follow the regularized leader and its linear-loss
specialization, regularized follow the leader, after Hazan, "Introduction to
Online Convex Optimization", second edition, Chapter 5.

Rounds are zero-indexed: `x 0` minimizes the regularizer alone and `x (t + 1)`
minimizes the regularizer plus the losses of rounds below `t + 1`. The source
counts rounds from one, so every statement here is shifted down by one.

Strong convexity is with respect to one fixed ambient norm, through Mathlib
`StrongConvexOn`, and no derivatives appear anywhere. The source Hessian local
norms are out of scope.

The main regret theorem is the sharper bound: regret at most the regularizer
gap plus the sum of squared per-round constants over twice the strong
convexity modulus. The source constant `2 * η` form is a weaker corollary,
also stated.

Lazy mirror descent equals regularized follow the leader for linear losses,
with the derivative selection as data `R'`. The source Bregman divergence of
`x` from `y` is `bregman R R' y x` of Atlas
`MathlibExt.Analysis.Convex.MirrorDescent`.

Out of scope: the entropic and exponentiated-gradient specialization, adaptive
regularizers, follow the perturbed leader, and uniqueness of runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.FollowTheRegularizedLeader

open MathlibExt.Analysis.Convex.MirrorDescent
open MathlibExt.Analysis.Convex.StrongConvexMinimizer
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

section FTRL

variable [NormedSpace ℝ E]

/-- Cumulative objective minimized at round `t`: the regularizer plus the
losses of rounds below `t`. -/
noncomputable def cumObj (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) : ℝ :=
  ψ y + ∑ s ∈ Finset.range t, ℓ s y

/-- An FTRL run: every iterate lies in `K` and minimizes the cumulative
objective over `K`. The predicate sees only the realized loss sequence, so
adaptive adversaries are covered. -/
def IsFTRLRun (K : Set E) (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) : Prop :=
  ∀ t, x t ∈ K ∧ IsMinOn (cumObj ψ ℓ t) K (x t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- In a topological space, if the set is nonempty and compact and the
regularizer and every loss are continuous on the set, then an FTRL run on the
set exists. -/
theorem exists_isFTRLRun [TopologicalSpace E]
    {K : Set E} {ψ : E → ℝ} {ℓ : ℕ → E → ℝ} (hK : IsCompact K)
    (hne : K.Nonempty) (hψ : ContinuousOn ψ K) (hℓ : ∀ t, ContinuousOn (ℓ t) K) :
    ∃ x, IsFTRLRun K ψ ℓ x := by
  have hcont : ∀ t, ContinuousOn (cumObj ψ ℓ t) K := by
    intro t
    exact hψ.add (continuousOn_finsetSum (Finset.range t) (fun s _ => hℓ s))
  choose x hx using fun t => hK.exists_isMinOn hne (hcont t)
  exact ⟨x, hx⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- One-step unfolding of the cumulative objective. -/
private theorem cumObj_succ (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (t : ℕ) (y : E) :
    cumObj ψ ℓ (t + 1) y = cumObj ψ ℓ t y + ℓ t y := by
  simp only [cumObj, Finset.sum_range_succ, add_assoc]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Regret identity: regret equals the regularizer gap plus the per-round
stability gaps of the cumulative objective plus a final underestimation term. -/
theorem regret_eq (ψ : E → ℝ) (ℓ : ℕ → E → ℝ) (x : ℕ → E) (u : E) (T : ℕ) :
    ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t u) =
      ψ u - ψ (x 0) + ∑ t ∈ Finset.range T,
        (cumObj ψ ℓ (t + 1) (x t) - cumObj ψ ℓ (t + 1) (x (t + 1)))
      + (cumObj ψ ℓ T (x T) - cumObj ψ ℓ T u) := by
  induction T with
  | zero =>
    simp only [Finset.sum_range_zero, cumObj, add_zero]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, cumObj_succ ψ ℓ n (x n),
      cumObj_succ ψ ℓ n (x (n + 1)), cumObj_succ ψ ℓ n u]
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Regret from stability-gap bounds: when the iterate sequence is an FTRL run,
the comparator lies in the set, and for every round `t < T` the stability gap
`cumObj ψ ℓ (t + 1) (x t) - cumObj ψ ℓ (t + 1) (x (t + 1))` is at most `c t`,
regret over the rounds below `T` is at most the regularizer gap plus the sum of
`c t` over those rounds. -/
private theorem regret_le_of_gap_le {K : Set E} {ψ : E → ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E}
    (h : IsFTRLRun K ψ ℓ x) {u : E} (hu : u ∈ K) {T : ℕ} {c : ℕ → ℝ}
    (hc : ∀ t ∈ Finset.range T,
      cumObj ψ ℓ (t + 1) (x t) - cumObj ψ ℓ (t + 1) (x (t + 1)) ≤ c t) :
    ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ Finset.range T, c t := by
  have hT : cumObj ψ ℓ T (x T) - cumObj ψ ℓ T u ≤ 0 := by
    have hmin := (h T).2
    rw [isMinOn_iff] at hmin
    have hle := hmin u hu
    linarith
  rw [regret_eq ψ ℓ x u T]
  have hsum := Finset.sum_le_sum hc
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Be-the-leader bound (Hazan, Introduction to Online Convex Optimization,
second edition, Lemmas 5.3 and 5.4): when the iterate sequence is an FTRL run
and the comparator lies in the set, regret is at most the regularizer gap plus
the per-round cost of moving to the next iterate. -/
theorem be_the_leader {K ψ ℓ x} (h : IsFTRLRun K ψ ℓ x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t (x (t + 1))) := by
  have hgap : ∀ t ∈ Finset.range T,
      cumObj ψ ℓ (t + 1) (x t) - cumObj ψ ℓ (t + 1) (x (t + 1)) ≤
        ℓ t (x t) - ℓ t (x (t + 1)) := by
    intro t _
    have hmin := (h t).2
    rw [isMinOn_iff] at hmin
    have hle := hmin (x (t + 1)) (h (t + 1)).1
    rw [cumObj_succ ψ ℓ t (x t), cumObj_succ ψ ℓ t (x (t + 1))]
    linarith
  exact regret_le_of_gap_le h hu hgap

/-- If the regularizer is strongly convex with that modulus on the set and
every loss is convex on the set, then the cumulative objective of every round
is strongly convex with that modulus on the set. -/
theorem strongConvexOn_cumObj {K : Set E} {ψ : E → ℝ} {ℓ : ℕ → E → ℝ} {μ : ℝ}
    (hψ : StrongConvexOn K μ ψ)
    (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) (t : ℕ) : StrongConvexOn K μ (cumObj ψ ℓ t) := by
  induction t with
  | zero =>
    have h0 : cumObj ψ ℓ 0 = ψ := by
      funext y
      simp [cumObj]
    rw [h0]
    exact hψ
  | succ n ih =>
    have hfun : cumObj ψ ℓ (n + 1) = cumObj ψ ℓ n + ℓ n := by
      funext y
      rw [Pi.add_apply]
      exact cumObj_succ ψ ℓ n y
    rw [hfun]
    exact strongConvexOn_add_convexOn ih (hℓ n)

/-- Stability of FTRL iterates: when the iterate sequence is an FTRL run on
the set, the regularizer is strongly convex on the set with positive modulus,
every loss is convex on the set, and the per-round constants are nonnegative
numbers bounding the loss difference at the current iterate against any point
of the set by the constant times the distance, consecutive iterates move at
most `L t / μ`, and the per-round cost drop is at most `L t ^ 2 / μ`. -/
theorem stability {K : Set E} {ψ : E → ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E} {μ : ℝ} {L : ℕ → ℝ}
    (h : IsFTRLRun K ψ ℓ x) (hμ : 0 < μ)
    (hψ : StrongConvexOn K μ ψ) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t)) (hL0 : ∀ t, 0 ≤ L t)
    (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖) (t : ℕ) :
    ‖x t - x (t + 1)‖ ≤ L t / μ ∧ ℓ t (x t) - ℓ t (x (t + 1)) ≤ L t ^ 2 / μ := by
  have hxt : x t ∈ K := (h t).1
  have hxt1 : x (t + 1) ∈ K := (h (t + 1)).1
  have hg1 :=
    add_sq_le_of_isMinOn (strongConvexOn_cumObj hψ hℓ (t + 1)) hxt1 (h (t + 1)).2 hxt
  have hg0 := add_sq_le_of_isMinOn (strongConvexOn_cumObj hψ hℓ t) hxt (h t).2 hxt1
  have hLinst := hL t (x (t + 1)) hxt1
  rw [cumObj_succ ψ ℓ t (x t), cumObj_succ ψ ℓ t (x (t + 1))] at hg1
  have hnorm : ‖x (t + 1) - x t‖ = ‖x t - x (t + 1)‖ := norm_sub_rev _ _
  rw [hnorm] at hg0
  have hd : ‖x t - x (t + 1)‖ ≤ L t / μ := by
    by_cases hd0 : ‖x t - x (t + 1)‖ = 0
    · rw [hd0]
      exact div_nonneg (hL0 t) hμ.le
    · have hnpos : 0 < ‖x t - x (t + 1)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
      rw [le_div_iff₀ hμ]
      nlinarith [hg1, hg0, hLinst, hnpos]
  have hc : ℓ t (x t) - ℓ t (x (t + 1)) ≤ L t ^ 2 / μ := by
    have h7 : L t * ‖x t - x (t + 1)‖ ≤ L t * (L t / μ) :=
      mul_le_mul_of_nonneg_left hd (hL0 t)
    have h8 : L t * (L t / μ) = L t ^ 2 / μ := by
      rw [← mul_div_assoc, pow_two]
    linarith [hLinst, h7, h8]
  exact ⟨hd, hc⟩

/-- Fixed-norm analogue of Theorem 5.2 of Hazan, Introduction to Online Convex
Optimization (second edition), with a sharper constant: when the iterate
sequence is an FTRL run on the set, the regularizer is strongly convex on the
set with positive modulus, every loss is convex on the set, the per-round
constants are numbers bounding the loss difference at the current
iterate against any point of the set by the constant times the distance, and
the comparator lies in the set, regret is at most the regularizer gap plus
squared per-round constants over twice the modulus. -/
theorem regret_le_of_strongConvexOn {K : Set E} {ψ : E → ℝ} {ℓ : ℕ → E → ℝ} {x : ℕ → E}
    {μ : ℝ} {L : ℕ → ℝ} (h : IsFTRLRun K ψ ℓ x) (hμ : 0 < μ)
    (hψ : StrongConvexOn K μ ψ) (hℓ : ∀ t, ConvexOn ℝ K (ℓ t))
    (hL : ∀ t, ∀ y ∈ K, ℓ t (x t) - ℓ t y ≤ L t * ‖x t - y‖) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, (ℓ t (x t) - ℓ t u) ≤
      ψ u - ψ (x 0) + ∑ t ∈ Finset.range T, L t ^ 2 / (2 * μ) := by
  have hgap : ∀ t ∈ Finset.range T,
      cumObj ψ ℓ (t + 1) (x t) - cumObj ψ ℓ (t + 1) (x (t + 1)) ≤
        L t ^ 2 / (2 * μ) := by
    intro t _
    have hsc := strongConvexOn_cumObj hψ hℓ t
    have hxt : x t ∈ K := (h t).1
    have hxt1 : x (t + 1) ∈ K := (h (t + 1)).1
    have hg := add_sq_le_of_isMinOn hsc hxt (h t).2 hxt1
    have hLinst := hL t (x (t + 1)) hxt1
    rw [cumObj_succ ψ ℓ t (x t), cumObj_succ ψ ℓ t (x (t + 1))]
    have hnorm : ‖x (t + 1) - x t‖ = ‖x t - x (t + 1)‖ := norm_sub_rev _ _
    rw [hnorm] at hg
    have hcsq : L t * ‖x t - x (t + 1)‖ - μ / 2 * ‖x t - x (t + 1)‖ ^ 2 ≤
        L t ^ 2 / (2 * μ) := by
      have hμpos2 : (0 : ℝ) < 2 * μ := by linarith [hμ]
      rw [le_div_iff₀ hμpos2]
      nlinarith [sq_nonneg (L t - μ * ‖x t - x (t + 1)‖)]
    linarith [hLinst, hcsq]
  exact regret_le_of_gap_le h hu hgap

/-- An RFTL run (Hazan, Introduction to Online Convex Optimization, second
edition, Algorithm 13): every iterate lies in `K` and minimizes the scaled
cumulative linear loss plus the regularizer over `K`. -/
def IsRFTLRun (K : Set E) (R : E → ℝ) (η : ℝ) (g : ℕ → E →L[ℝ] ℝ) (x : ℕ → E) : Prop :=
  ∀ t, x t ∈ K ∧ IsMinOn (fun y => η * ∑ s ∈ Finset.range t, g s y + R y) K (x t)

/-- An RFTL run with positive step size is an FTRL run with the regularizer
scaled by one over the step size and with the linear maps as the losses. -/
theorem IsRFTLRun.isFTRLRun {K : Set E} {R : E → ℝ} {η : ℝ} {g : ℕ → E →L[ℝ] ℝ}
    {x : ℕ → E} (hη : 0 < η) (h : IsRFTLRun K R η g x) :
    IsFTRLRun K (fun y => R y / η) (fun t y => g t y) x := by
  intro t
  obtain ⟨hmem, hmin⟩ := h t
  refine ⟨hmem, ?_⟩
  have hfun : (fun y => η * ∑ s ∈ Finset.range t, g s y + R y) =
      fun y => η * cumObj (fun y => R y / η) (fun t y => g t y) t y := by
    funext y
    simp only [cumObj]
    have hηne : η ≠ 0 := ne_of_gt hη
    have hcancel : η * (R y / η) = R y := by field_simp
    rw [mul_add, hcancel]
    exact add_comm _ _
  rw [hfun] at hmin
  simp only [isMinOn_iff] at hmin ⊢
  intro y hy
  have hle := hmin y hy
  exact le_of_mul_le_mul_left hle hη

/-- Regret is at most the displayed bound: when the run is an RFTL run, the
regularizer is strongly convex on the set with the stated modulus, the step
size and the modulus are positive, and the comparator lies in the set, regret
is at most the regularizer gap over the step size plus the step size over
twice the modulus times squared gradient norms. -/
theorem rftl_regret_le {K : Set E} {σ η : ℝ} {R : E → ℝ} {g : ℕ → E →L[ℝ] ℝ} {x : ℕ → E}
    (hσ : 0 < σ) (hη : 0 < η) (hR : StrongConvexOn K σ R)
    (h : IsRFTLRun K R η g x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, g t (x t - u) ≤
      (R u - R (x 0)) / η + η / (2 * σ) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have hFTRL := IsRFTLRun.isFTRLRun hη h
  have hμ : 0 < σ / η := div_pos hσ hη
  have hψ : StrongConvexOn K (σ / η) (fun y => R y / η) := by
    obtain ⟨hK, hsec⟩ := hR
    refine ⟨hK, fun y hy z hz a b ha hb hab => ?_⟩
    have h1 := hsec hy hz ha hb hab
    simp only [smul_eq_mul] at h1
    simp only [smul_eq_mul]
    have hηnn : (0 : ℝ) ≤ η⁻¹ := inv_nonneg.mpr hη.le
    have h2 := mul_le_mul_of_nonneg_left h1 hηnn
    rw [div_eq_mul_inv _ η]
    linear_combination h2
  have hℓconv : ∀ t, ConvexOn ℝ K (fun y => g t y) := by
    intro t
    obtain ⟨hK, -⟩ := hR
    refine ⟨hK, fun y hy z hz a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have hlin : g t (a • y + b • z) = a * g t y + b * g t z := by simp
    linarith [hlin]
  have hLbd : ∀ t, ∀ y ∈ K, (fun t y => g t y) t (x t) - (fun t y => g t y) t y ≤
      ‖g t‖ * ‖x t - y‖ := by
    intro t y _
    change g t (x t) - g t y ≤ ‖g t‖ * ‖x t - y‖
    rw [← map_sub]
    have hnorm := (g t).le_opNorm (x t - y)
    rw [Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans hnorm
  have hmain := regret_le_of_strongConvexOn hFTRL hμ hψ hℓconv hLbd hu T
  have hLHS : ∑ t ∈ Finset.range T, (g t (x t) - g t u) =
      ∑ t ∈ Finset.range T, g t (x t - u) :=
    Finset.sum_congr rfl (fun t _ => by rw [← map_sub])
  have hgap : R u / η - R (x 0) / η = (R u - R (x 0)) / η := by rw [sub_div]
  have hpt : ∀ t : ℕ, ‖g t‖ ^ 2 / (2 * (σ / η)) = η / (2 * σ) * ‖g t‖ ^ 2 := by
    intro t
    have hσne : σ ≠ 0 := ne_of_gt hσ
    have hηne : η ≠ 0 := ne_of_gt hη
    field_simp
  have hsum : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 / (2 * (σ / η)) =
      η / (2 * σ) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun t _ => hpt t)
  simpa [hLHS, hgap, hsum] using hmain

/-- Regret is at most the displayed bound: for an RFTL run with positive step
size, the regularizer one-strongly-convex on the set, and the comparator in
the set, the constant form (Hazan, Introduction to Online Convex Optimization,
second edition) is twice the step size times squared gradient norms plus the
regularizer gap over the step size. -/
theorem rftl_regret_le_hazan {K : Set E} {η : ℝ} {R : E → ℝ} {g : ℕ → E →L[ℝ] ℝ}
    {x : ℕ → E} (hη : 0 < η) (hR : StrongConvexOn K 1 R) (h : IsRFTLRun K R η g x)
    {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, g t (x t - u) ≤
      2 * η * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 + (R u - R (x 0)) / η := by
  have hmain := rftl_regret_le one_pos hη hR h hu T
  have hS : 0 ≤ ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 :=
    Finset.sum_nonneg (fun t _ => sq_nonneg _)
  have hη2 : η / (2 * 1) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤
      2 * η * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
    have e21 : (2 : ℝ) * 1 = 2 := by norm_num
    have hle : η / (2 * 1) ≤ 2 * η := by
      rw [e21]
      linarith [hη.le]
    exact mul_le_mul_of_nonneg_right hle hS
  linarith [hmain, hη2]

/-- Linearization: at every round the loss at the comparator is at least its
value at the iterate plus the linear map applied to the comparator minus the
iterate; then the regret against the comparator is at most the linearized
regret, `∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤
∑ t ∈ Finset.range T, g t (x t - u)`. -/
theorem regret_le_linearized {f : ℕ → E → ℝ} {g : ℕ → E →L[ℝ] ℝ} {x : ℕ → E} {u : E}
    (hsub : ∀ t, f t (x t) + g t (u - x t) ≤ f t u) (T : ℕ) :
    ∑ t ∈ Finset.range T, (f t (x t) - f t u) ≤ ∑ t ∈ Finset.range T, g t (x t - u) := by
  apply Finset.sum_le_sum
  intro t _
  have h := hsub t
  have hneg : g t (u - x t) = -g t (x t - u) := by
    have e1 : u - x t = -(x t - u) := (neg_sub _ _).symm
    rw [e1, map_neg]
  linarith [h, hneg]

/-- If every term of a real sequence lies between zero and `G`, the sum of the
squares of its terms below `T` is at most `T * G ^ 2`. -/
private theorem sum_sq_le_of_le {n : ℕ → ℝ} {G : ℝ} (hn : ∀ t, 0 ≤ n t) (hG : ∀ t, n t ≤ G)
    (T : ℕ) : ∑ t ∈ Finset.range T, n t ^ 2 ≤ T * G ^ 2 := by
  have hterm : ∀ t ∈ Finset.range T, n t ^ 2 ≤ G ^ 2 :=
    fun t _ => pow_le_pow_left₀ (hn t) (hG t) 2
  have hcard := Finset.sum_le_card_nsmul (Finset.range T) (fun t => n t ^ 2) (G ^ 2) hterm
  rw [Finset.card_range] at hcard
  rwa [nsmul_eq_mul] at hcard

/-- Tuned sharp form: for an RFTL run whose regularizer is strongly convex
on the set with positive modulus, when for every comparator in the set the
regularizer gap from the initial iterate is at most the squared diameter
bound, every gradient norm is at most the gradient bound, both bounds and
the horizon are positive, the step size is the diameter bound over the
gradient bound times the root of twice the modulus over the horizon, and
the comparator lies in the set, regret is at most the diameter bound times
the gradient bound times the root of twice the horizon over the modulus. -/
theorem rftl_regret_le_tuned {K : Set E} {R : E → ℝ} {σ η D G : ℝ} {g : ℕ → E →L[ℝ] ℝ}
    {x : ℕ → E} (hσ : 0 < σ) (hD : 0 < D) (hG : 0 < G) (hR : StrongConvexOn K σ R)
    (h : IsRFTLRun K R η g x) (hRrange : ∀ u ∈ K, R u - R (x 0) ≤ D ^ 2)
    (hg : ∀ t, ‖g t‖ ≤ G) {u : E} (hu : u ∈ K) (T : ℕ) (hT : 0 < T)
    (hη : η = D / G * Real.sqrt (2 * σ / T)) :
    ∑ t ∈ Finset.range T, g t (x t - u) ≤ D * G * Real.sqrt (2 * T / σ) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2σT : (0 : ℝ) < 2 * σ / T := div_pos (mul_pos (by norm_num) hσ) hTpos
  have hspos : (0 : ℝ) < Real.sqrt (2 * σ / T) := Real.sqrt_pos.mpr h2σT
  have hηpos : 0 < η := by
    rw [hη]
    exact mul_pos (div_pos hD hG) hspos
  have hmain := rftl_regret_le hσ hηpos hR h hu T
  have hS : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ T * G ^ 2 :=
    sum_sq_le_of_le (fun t => norm_nonneg (g t)) hg T
  have hle := hRrange u hu
  have hgap : (R u - R (x 0)) / η ≤ D ^ 2 / η := by gcongr
  have hcoef : (0 : ℝ) ≤ η / (2 * σ) := div_nonneg hηpos.le (mul_nonneg (by norm_num) hσ.le)
  have hsumle : η / (2 * σ) * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤
      η / (2 * σ) * (T * G ^ 2) :=
    mul_le_mul_of_nonneg_left hS hcoef
  have hcomb : ∑ t ∈ Finset.range T, g t (x t - u) ≤
      D ^ 2 / η + η / (2 * σ) * (T * G ^ 2) := by
    linarith [hmain, hgap, hsumle]
  subst hη
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hσne : σ ≠ 0 := ne_of_gt hσ
  have hGne : G ≠ 0 := ne_of_gt hG
  have hDne : D ≠ 0 := ne_of_gt hD
  have h2Tσpos : (0 : ℝ) < 2 * T / σ := div_pos (mul_pos (by norm_num) hTpos) hσ
  have hs2 : Real.sqrt (2 * σ / T) ^ 2 = 2 * σ / T := Real.sq_sqrt h2σT.le
  have hsne : Real.sqrt (2 * σ / T) ≠ 0 := ne_of_gt hspos
  have hrs : Real.sqrt (2 * T / σ) * Real.sqrt (2 * σ / T) = 2 := by
    have hmul : (2 * T / σ) * (2 * σ / T) = 4 := by
      field_simp
      ring
    have hsqrt : Real.sqrt ((2 * T / σ) * (2 * σ / T)) = 2 := by
      rw [hmul]
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    have hsplit : Real.sqrt ((2 * T / σ) * (2 * σ / T)) =
        Real.sqrt (2 * T / σ) * Real.sqrt (2 * σ / T) :=
      Real.sqrt_mul h2Tσpos.le _
    rw [← hsplit, hsqrt]
  have hsT : Real.sqrt (2 * σ / T) ^ 2 * T = 2 * σ := by
    rw [hs2]
    exact div_mul_cancel₀ _ hTne
  have hfin : D ^ 2 / (D / G * Real.sqrt (2 * σ / T)) +
      (D / G * Real.sqrt (2 * σ / T)) / (2 * σ) * (T * G ^ 2) ≤
      D * G * Real.sqrt (2 * T / σ) := by
    have e1a : D ^ 2 / (D / G * Real.sqrt (2 * σ / T)) =
        D * G / Real.sqrt (2 * σ / T) := by
      field_simp
    have e1b : D * G / Real.sqrt (2 * σ / T) =
        D * G * Real.sqrt (2 * T / σ) / 2 := by
      rw [div_eq_div_iff hsne (by norm_num)]
      linear_combination (-(D * G)) * hrs
    have e2a : (D / G * Real.sqrt (2 * σ / T)) / (2 * σ) * (T * G ^ 2) =
        D * G * Real.sqrt (2 * σ / T) * T / (2 * σ) := by
      field_simp
    have e2b : D * G * Real.sqrt (2 * σ / T) * T / (2 * σ) =
        D * G * Real.sqrt (2 * T / σ) / 2 := by
      have h2σne : (2 : ℝ) * σ ≠ 0 := mul_ne_zero (by norm_num) hσne
      rw [div_eq_div_iff h2σne (by norm_num)]
      linear_combination (-(D * G * T * Real.sqrt (2 * σ / T))) * hrs +
        (D * G * Real.sqrt (2 * T / σ)) * hsT
    linarith
  linarith [hcomb, hfin]

/-- Tuned source form at modulus one, the tuned bound of Theorem 5.2 of
Hazan, Introduction to Online Convex Optimization (second edition), in
fixed-norm form: for an RFTL run whose regularizer is one-strongly-convex
on the set, when for every comparator in the set the regularizer gap from
the initial iterate is at most the squared diameter bound, every gradient
norm is at most the gradient bound, both bounds and the horizon are
positive, the step size is the diameter bound divided by the product of
the gradient bound and the root of twice the horizon, and the comparator
lies in the set, regret is at most twice the diameter bound times the
gradient bound times the root of twice the horizon. -/
theorem rftl_regret_le_tuned_hazan {K : Set E} {R : E → ℝ} {η D G : ℝ} {g : ℕ → E →L[ℝ] ℝ}
    {x : ℕ → E} (hD : 0 < D) (hG : 0 < G) (hR : StrongConvexOn K 1 R)
    (h : IsRFTLRun K R η g x) (hRrange : ∀ u ∈ K, R u - R (x 0) ≤ D ^ 2)
    (hg : ∀ t, ‖g t‖ ≤ G) {u : E} (hu : u ∈ K) (T : ℕ) (hT : 0 < T)
    (hη : η = D / (G * Real.sqrt (2 * T))) :
    ∑ t ∈ Finset.range T, g t (x t - u) ≤ 2 * D * G * Real.sqrt (2 * T) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h2T : (0 : ℝ) < 2 * T := mul_pos (by norm_num) hTpos
  have hspos : (0 : ℝ) < Real.sqrt (2 * T) := Real.sqrt_pos.mpr h2T
  have hηpos : 0 < η := by
    rw [hη]
    exact div_pos hD (mul_pos hG hspos)
  have hmain := rftl_regret_le_hazan hηpos hR h hu T
  have hS : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ T * G ^ 2 :=
    sum_sq_le_of_le (fun t => norm_nonneg (g t)) hg T
  have hle := hRrange u hu
  have hgap : (R u - R (x 0)) / η ≤ D ^ 2 / η := by gcongr
  have h2η : (0 : ℝ) ≤ 2 * η := mul_nonneg (by norm_num) hηpos.le
  have hmul : 2 * η * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ 2 * η * (T * G ^ 2) :=
    mul_le_mul_of_nonneg_left hS h2η
  have hcomb : ∑ t ∈ Finset.range T, g t (x t - u) ≤
      2 * η * (T * G ^ 2) + D ^ 2 / η := by
    linarith [hmain, hgap, hmul]
  subst hη
  have hs2 : Real.sqrt (2 * T) ^ 2 = 2 * T := Real.sq_sqrt h2T.le
  have hsne : Real.sqrt (2 * T) ≠ 0 := ne_of_gt hspos
  have hGne : G ≠ 0 := ne_of_gt hG
  have hDne : D ≠ 0 := ne_of_gt hD
  have hfin : 2 * (D / (G * Real.sqrt (2 * T))) * (T * G ^ 2) +
      D ^ 2 / (D / (G * Real.sqrt (2 * T))) ≤
      2 * D * G * Real.sqrt (2 * T) := by
    have f1 : 2 * (D / (G * Real.sqrt (2 * T))) * (T * G ^ 2) =
        D * G * Real.sqrt (2 * T) := by
      have e2a : 2 * (D / (G * Real.sqrt (2 * T))) * (T * G ^ 2) =
          2 * D * T * G / Real.sqrt (2 * T) := by
        field_simp
      have e2b : 2 * D * T * G / Real.sqrt (2 * T) = D * G * Real.sqrt (2 * T) := by
        rw [div_eq_iff hsne]
        have e : D * G * Real.sqrt (2 * T) * Real.sqrt (2 * T) =
            D * G * (Real.sqrt (2 * T) ^ 2) := by
          ring
        rw [e, hs2]
        ring
      rw [e2a, e2b]
    have f2 : D ^ 2 / (D / (G * Real.sqrt (2 * T))) = D * G * Real.sqrt (2 * T) := by
      field_simp
    linarith [f1, f2]
  linarith [hcomb, hfin]

/-- Telescoping of the derivative selection along a lazy sequence: when the
selection at the next lazy point is the selection at the current one minus
the step size times the round gradient, the selection at round `t` is the
initial selection minus the step size times the sum of gradients below `t`. -/
theorem lazyDual_telescope (R' : E → E →L[ℝ] ℝ) (y : ℕ → E)
    (g : ℕ → E →L[ℝ] ℝ) (η : ℝ)
    (hstep : ∀ t, R' (y (t + 1)) = R' (y t) - η • g t) (t : ℕ) :
    R' (y t) = R' (y 0) - η • ∑ s ∈ Finset.range t, g s := by
  induction t with
  | zero =>
    simp
  | succ n ih =>
    have hstepn := hstep n
    rw [Finset.sum_range_succ, hstepn, ih, smul_add, sub_sub]

/-- Lazy mirror descent equals RFTL for linear losses (Hazan, Introduction to
Online Convex Optimization, second edition, Lemma 5.5): at the lazy point
after at least one round, for every round index, minimizing the Bregman
objective, with the divergence of `z` from `y` given by Atlas
`MathlibExt.Analysis.Convex.MirrorDescent.bregman` (base point first, target
second), is minimizing the RFTL objective. The derivative selection `R'` is
data: it vanishes at the initial lazy point, and at every round it updates by
subtracting the step size times the round gradient, with no differentiability
hypothesis. -/
theorem lazyMD_eq_rftl {K : Set E} {R : E → ℝ} {R' : E → E →L[ℝ] ℝ} {y : ℕ → E}
    {g : ℕ → E →L[ℝ] ℝ} {η : ℝ} (hinit : R' (y 0) = 0)
    (hdual : ∀ t, R' (y (t + 1)) = R' (y t) - η • g t) (t : ℕ) (x : E) :
    IsMinOn (fun z => bregman R R' (y (t + 1)) z) K x ↔
      IsMinOn (fun z => η * ∑ s ∈ Finset.range (t + 1), g s z + R z) K x := by
  have htele := lazyDual_telescope R' y g η hdual (t + 1)
  rw [hinit] at htele
  have hR' : R' (y (t + 1)) = -(η • ∑ s ∈ Finset.range (t + 1), g s) := by
    rw [htele]
    exact zero_sub _
  have hfun : (fun z => bregman R R' (y (t + 1)) z) = fun z =>
      (η * ∑ s ∈ Finset.range (t + 1), g s z + R z) +
        (-(R (y (t + 1)) + η * ∑ s ∈ Finset.range (t + 1), g s (y (t + 1)))) := by
    funext z
    simp only [bregman]
    rw [hR']
    simp only [neg_apply, smul_apply, map_sub, sum_apply, smul_eq_mul]
    ring
  rw [hfun]
  simp only [isMinOn_iff, add_le_add_iff_right]

end FTRL

section Euclidean

variable [InnerProductSpace ℝ E]

/-- Lazy online gradient descent regret (Hazan, Introduction to Online Convex
Optimization, second edition, Section 5.4.1): in a real inner product space,
when the set is convex, the step size is positive, the run is an RFTL run with
the half squared distance regularizer from the center and inner-product linear
losses, and the comparator lies in the set, regret is at most the squared
distance from the center to the comparator over twice the step size plus the
step size over two times squared gradient norms. -/
theorem lazyOGD_regret_le {K : Set E} {η : ℝ} {g : ℕ → E} {x : ℕ → E} {x0 : E} (hη : 0 < η)
    (hK : Convex ℝ K) (h : IsRFTLRun K
    (fun x => ‖x - x0‖ ^ 2 / 2) η (fun s => innerSL ℝ (g s)) x) {u : E} (hu : u ∈ K) (T : ℕ) :
    ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫_ℝ ≤
      ‖u - x0‖ ^ 2 / (2 * η) + η / 2 * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 := by
  have hR := strongConvexOn_half_sq_dist x0 hK
  have hmain := rftl_regret_le one_pos hη hR h hu T
  simp only [innerSL_apply_apply, innerSL_apply_norm] at hmain ⊢
  have hηne : η ≠ 0 := ne_of_gt hη
  have hdrop : (‖u - x0‖ ^ 2 / 2 - ‖x 0 - x0‖ ^ 2 / 2) / η ≤
      ‖u - x0‖ ^ 2 / (2 * η) := by
    have hB : (0 : ℝ) ≤ (‖x 0 - x0‖ ^ 2 / 2) / η :=
      div_nonneg (by positivity) hη.le
    have he : (‖u - x0‖ ^ 2 / 2 - ‖x 0 - x0‖ ^ 2 / 2) / η =
        ‖u - x0‖ ^ 2 / (2 * η) - (‖x 0 - x0‖ ^ 2 / 2) / η := by
      field_simp
    linarith [hB, he]
  linarith [hmain, hdrop]

/-- RFTL with the half squared distance regularizer is exactly lazy projected
descent: minimizing its objective is, for points in the feasible set, finding
the nearest point in `K` to the center minus the step size times the
cumulative gradient. -/
theorem rftl_eq_lazyProjGD {K : Set E} {η : ℝ} {g : ℕ → E} {x0 x : E} (t : ℕ) :
    IsMinOn (fun y => η * ∑ s ∈ Finset.range t, innerSL ℝ (g s) y + ‖y - x0‖ ^ 2 / 2)
      K x ↔
      IsMinOn (fun y => ‖y - (x0 - η • ∑ s ∈ Finset.range t, g s)‖ ^ 2 / 2) K x := by
  have hfun : (fun y => η * ∑ s ∈ Finset.range t, innerSL ℝ (g s) y + ‖y - x0‖ ^ 2 / 2) =
      fun y => (‖y - (x0 - η • ∑ s ∈ Finset.range t, g s)‖ ^ 2 / 2) +
        ((‖x0‖ ^ 2 - ‖x0 - η • ∑ s ∈ Finset.range t, g s‖ ^ 2) / 2) := by
    funext y
    simp only [innerSL_apply_apply, ← sum_inner, norm_sub_sq_real]
    rw [real_inner_comm y (∑ s ∈ Finset.range t, g s)]
    simp only [inner_sub_right, inner_smul_right]
    ring
  rw [hfun]
  simp only [isMinOn_iff, add_le_add_iff_right]

/-- Tuned lazy gradient form (Hazan, Introduction to Online Convex
Optimization, second edition): in a real inner product space, when the set is
convex, the run is an RFTL run with the half squared distance regularizer from
the center and inner-product linear losses, the comparator lies in the set,
`D` bounds the distance from the center to the comparator, `G` bounds every
gradient norm, both bounds are positive, the horizon is positive, and the step
size is tuned to the distance bound divided by the product of the gradient
bound and the root of the horizon, regret is at most twice `G` times `D`
times the root of the horizon. -/
theorem lazyOGD_regret_le_hazan {K : Set E} {η D G : ℝ} {g : ℕ → E} {x : ℕ → E} {x0 : E}
    (hK : Convex ℝ K)
    (h : IsRFTLRun K (fun x => ‖x - x0‖ ^ 2 / 2) η (fun s => innerSL ℝ (g s)) x)
    {u : E} (hu : u ∈ K) (huD : ‖u - x0‖ ≤ D) (hg : ∀ t, ‖g t‖ ≤ G)
    (hD : 0 < D) (hG : 0 < G) (T : ℕ) (hT : 0 < T) (hη : η = D / (G * Real.sqrt T)) :
    ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫_ℝ ≤ 2 * G * D * Real.sqrt T := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hspos : (0 : ℝ) < Real.sqrt T := Real.sqrt_pos.mpr hTpos
  have hηpos : 0 < η := by
    rw [hη]
    exact div_pos hD (mul_pos hG hspos)
  have hmain := lazyOGD_regret_le hηpos hK h hu T
  have hS : ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ T * G ^ 2 :=
    sum_sq_le_of_le (fun t => norm_nonneg (g t)) hg T
  have hle : ‖u - x0‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huD 2
  have hgap : ‖u - x0‖ ^ 2 / (2 * η) ≤ D ^ 2 / (2 * η) := by gcongr
  have hmul : η / 2 * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 ≤ η / 2 * (T * G ^ 2) :=
    mul_le_mul_of_nonneg_left hS (div_nonneg hηpos.le (by norm_num))
  have hcomb : ∑ t ∈ Finset.range T, ⟪g t, x t - u⟫_ℝ ≤
      D ^ 2 / (2 * η) + η / 2 * (T * G ^ 2) := by
    linarith [hmain, hgap, hmul]
  subst hη
  have hs2 : Real.sqrt T ^ 2 = T := Real.sq_sqrt hTpos.le
  have hsne : Real.sqrt T ≠ 0 := ne_of_gt hspos
  have hGne : G ≠ 0 := ne_of_gt hG
  have hDne : D ≠ 0 := ne_of_gt hD
  have hfin : D ^ 2 / (2 * (D / (G * Real.sqrt T))) +
      D / (G * Real.sqrt T) / 2 * (T * G ^ 2) ≤
      2 * G * D * Real.sqrt T := by
    have f1 : D ^ 2 / (2 * (D / (G * Real.sqrt T))) = G * D * Real.sqrt T / 2 := by
      field_simp
    have f2 : D / (G * Real.sqrt T) / 2 * (T * G ^ 2) = G * D * Real.sqrt T / 2 := by
      have e2a : D / (G * Real.sqrt T) / 2 * (T * G ^ 2) =
          D * G * T / (2 * Real.sqrt T) := by
        field_simp
      have e2b : D * G * T / (2 * Real.sqrt T) = G * D * Real.sqrt T / 2 := by
        have h2s : (0 : ℝ) < 2 * Real.sqrt T := mul_pos (by norm_num) hspos
        rw [div_eq_iff (ne_of_gt h2s)]
        have e : G * D * Real.sqrt T / 2 * (2 * Real.sqrt T) =
            G * D * (Real.sqrt T ^ 2) := by
          ring
        rw [e, hs2]
        ring
      rw [e2a, e2b]
    have hnn : (0 : ℝ) ≤ G * D * Real.sqrt T / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hG.le hD.le) hspos.le) (by norm_num)
    linarith [f1, f2, hnn]
  linarith [hcomb, hfin]

end Euclidean

end Cslib.MachineLearning.FollowTheRegularizedLeader
