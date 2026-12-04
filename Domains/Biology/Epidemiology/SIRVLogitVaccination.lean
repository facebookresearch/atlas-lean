/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Threshold dynamics of the SIRV model with logit vaccination decisions

Placeholder.
-/

@[expose] public section

open Real Filter Set Matrix
open scoped Topology

namespace Domains.Biology.Epidemiology.SIRVLogitVaccination

/-- **Parameters of the SIRV model with logit vaccination decisions.** -/
structure Params where
  /-- recruitment rate `A` -/
  A : ℝ
  /-- transmission coefficient `β` -/
  β : ℝ
  /-- death rate `d` -/
  d : ℝ
  /-- recovery rate `r` -/
  r : ℝ
  /-- incidence exponent `q` -/
  q : ℝ
  /-- perceived cost `α` of vaccination -/
  α : ℝ
  /-- degree of rationality `k` -/
  k : ℝ
  /-- fraction `ϕ` of susceptibles facing the decision per unit time -/
  ϕ : ℝ

-- The smoothed best response `s(W) = 1 / (1 + e^{-k W})` (Mathlib's `Real.sigmoid` of `k W`).
noncomputable def vaccProb (k W : ℝ) : ℝ := sigmoid (k * W)

-- The total population `N = S + I + R + V` of a state `(S, I, R, V) = (x 0, x 1, x 2, x 3)`.
def total (x : Fin 4 → ℝ) : ℝ := x 0 + x 1 + x 2 + x 3

-- The incidence `β S I / n^q` computed with a given total `n`.
noncomputable def incidenceAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  p.β * x 0 * x 1 / n ^ p.q

-- The payoff difference `W = β I / n^q - α` computed with a given total `n`.
noncomputable def payoffAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  p.β * x 1 / n ^ p.q - p.α

-- The SIRV vector field computed with a given total `n` in the incidence and the payoff.
noncomputable def fieldAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![p.A - incidenceAt p n x - p.d * x 0 - x 0 * (p.ϕ * vaccProb p.k (payoffAt p n x)),
    incidenceAt p n x - (p.r + p.d) * x 1,
    p.r * x 1 - p.d * x 2,
    x 0 * (p.ϕ * vaccProb p.k (payoffAt p n x)) - p.d * x 3]

-- The SIRV vector field, with `N = total x`.
noncomputable def field (p : Params) (x : Fin 4 → ℝ) : Fin 4 → ℝ := fieldAt p (total x) x

-- The region `Γ = {x ∈ ℝ⁴₊ : N ≤ A / d}`.
def region (p : Params) : Set (Fin 4 → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ total x ≤ p.A / p.d}

-- Solutions on `[0, T]`.
def IsSolutionOn (p : Params) (T : ℝ) (x : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt x (field p (x t)) t

-- Forward solutions, defined for all `t ≥ 0`.
def IsSolution (p : Params) (x : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (field p (x t)) t

-- The disease-free equilibrium `E₀ = (S₀*, 0, 0, V₀*)`, with `S₀* = A / (d + ϕ s(-α))`.
noncomputable def dfe (p : Params) : Fin 4 → ℝ :=
  ![p.A / (p.d + p.ϕ * vaccProb p.k (-p.α)), 0, 0,
    p.ϕ * vaccProb p.k (-p.α) * (p.A / (p.d + p.ϕ * vaccProb p.k (-p.α))) / p.d]

-- The basic reproduction number, as the page writes it.
noncomputable def R0 (p : Params) : ℝ :=
  2 * p.β * p.A /
    ((p.A / p.d) ^ p.q * (p.r + p.d) * (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))))

-- The `1 × 1` new-infection matrix `F = (β S₀* / (A / d)^q)` of the next-generation method.
noncomputable def ngmF (p : Params) : Matrix (Fin 1) (Fin 1) ℝ :=
  (p.β * dfe p 0 / (p.A / p.d) ^ p.q) • 1

-- The `1 × 1` transition matrix `V = (r + d)` of the next-generation method.
noncomputable def ngmV (p : Params) : Matrix (Fin 1) (Fin 1) ℝ := (p.r + p.d) • 1

/-! ### The smoothed best response -/

private theorem sigmoid_eq_tanh (x : ℝ) : sigmoid x = (1 + tanh (x / 2)) / 2 := by
  have h1 : exp (-x) = exp (-(x / 2)) * exp (-(x / 2)) := by rw [← exp_add]; ring_nf
  have h2 : exp (-(x / 2)) = (exp (x / 2))⁻¹ := exp_neg _
  have ha : 0 < exp (x / 2) := exp_pos _
  rw [sigmoid_def, tanh_eq, h1, h2]
  field_simp
  ring

theorem vaccProb_pos (k W : ℝ) : 0 < vaccProb k W := sigmoid_pos _

theorem vaccProb_lt_one (k W : ℝ) : vaccProb k W < 1 := sigmoid_lt_one _

theorem vaccProb_eq_tanh (k W : ℝ) : vaccProb k W = (1 + tanh (k * W / 2)) / 2 :=
  sigmoid_eq_tanh _

theorem vaccProb_sub (k Wp Wn : ℝ) :
    vaccProb k (Wp - Wn) = exp (k * Wp) / (exp (k * Wp) + exp (k * Wn)) := by
  have h := softmax_pair (k * Wn) (k * Wp)
  rw [softmax, Fin.sum_univ_two] at h
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  rw [vaccProb, mul_sub, ← h, add_comm]

theorem vaccProb_zero (W : ℝ) : vaccProb 0 W = 1 / 2 := by
  simp [vaccProb]

theorem vaccProb_mono {k : ℝ} (hk : 0 ≤ k) {W W' : ℝ} (h : W ≤ W') :
    vaccProb k W ≤ vaccProb k W' :=
  sigmoid_le (mul_le_mul_of_nonneg_left h hk)

theorem tendsto_vaccProb_of_pos {W : ℝ} (hW : 0 < W) :
    Tendsto (fun k => vaccProb k W) atTop (𝓝 1) :=
  tendsto_sigmoid_atTop.comp (tendsto_id.atTop_mul_const hW)

theorem tendsto_vaccProb_of_neg {W : ℝ} (hW : W < 0) :
    Tendsto (fun k => vaccProb k W) atTop (𝓝 0) :=
  tendsto_sigmoid_atBot.comp (tendsto_id.atTop_mul_const_of_neg hW)

theorem hasDerivAt_vaccProb (k W : ℝ) :
    HasDerivAt (vaccProb k) (k * (sigmoid (k * W) * (1 - sigmoid (k * W)))) W := by
  have h := (hasDerivAt_sigmoid (k * W)).comp W ((hasDerivAt_id W).const_mul k)
  show HasDerivAt (fun x => sigmoid (k * x)) _ W
  simpa [Function.comp_def, mul_comm] using h

-- At `I = 0` the payoff difference is `-α`, and `s(-α) = (1 - tanh (k α / 2)) / 2`.
theorem vaccProb_neg_eq (k α : ℝ) : vaccProb k (-α) = (1 - tanh (k * α / 2)) / 2 := by
  rw [vaccProb_eq_tanh, mul_neg, neg_div, tanh_neg, sub_eq_add_neg]

/-! ### Algebra of the vector field -/

variable {p : Params}

-- The four rates add up to `A - d N`, whatever total `n` the incidence and payoff use.
theorem sum_fieldAt (p : Params) (n : ℝ) (x : Fin 4 → ℝ) :
    fieldAt p n x 0 + fieldAt p n x 1 + fieldAt p n x 2 + fieldAt p n x 3 =
      p.A - p.d * total x := by
  simp only [fieldAt, total, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem field_zero_eq (p : Params) (x : Fin 4 → ℝ) :
    field p x 0 = p.A - incidenceAt p (total x) x - p.d * x 0 -
      x 0 * (p.ϕ * vaccProb p.k (payoffAt p (total x) x)) := rfl

theorem field_one_eq (p : Params) (x : Fin 4 → ℝ) :
    field p x 1 = (p.β * x 0 / total x ^ p.q - (p.r + p.d)) * x 1 := by
  have h : field p x 1 = p.β * x 0 * x 1 / total x ^ p.q - (p.r + p.d) * x 1 := rfl
  rw [h, sub_mul, div_mul_eq_mul_div]

theorem field_two_eq (p : Params) (x : Fin 4 → ℝ) : field p x 2 = p.r * x 1 - p.d * x 2 := rfl

theorem field_three_eq (p : Params) (x : Fin 4 → ℝ) :
    field p x 3 = x 0 * (p.ϕ * vaccProb p.k (payoffAt p (total x) x)) - p.d * x 3 := rfl

-- With no susceptibles, `S` grows at rate `A`.
theorem field_zero_of_eq_zero (p : Params) {x : Fin 4 → ℝ} (h : x 0 = 0) : field p x 0 = p.A := by
  rw [field_zero_eq, incidenceAt, h]
  simp

/-! ### The disease-free equilibrium and `R₀` -/

-- `d + ϕ s(-α) > 0`.
theorem dfe_denom_pos (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : 0 < p.d + p.ϕ * vaccProb p.k (-p.α) := by
  have := vaccProb_pos p.k (-p.α)
  positivity

theorem dfe_zero_pos (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : 0 < dfe p 0 := by
  have := dfe_denom_pos hd hϕ
  simp only [dfe, Matrix.cons_val_zero]
  positivity

theorem total_dfe (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : total (dfe p) = p.A / p.d := by
  have := dfe_denom_pos hd hϕ
  simp only [total, dfe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem dfe_mem_region (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : dfe p ∈ region p := by
  refine ⟨fun i => ?_, (total_dfe hd hϕ).le⟩
  have := dfe_denom_pos hd hϕ
  have := vaccProb_pos p.k (-p.α)
  fin_cases i <;> simp [dfe] <;> positivity

theorem field_dfe (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) : field p (dfe p) = 0 := by
  have hD := dfe_denom_pos (p := p) hd hϕ
  have hpay : payoffAt p (total (dfe p)) (dfe p) = -p.α := by simp [payoffAt, dfe]
  have hinc : incidenceAt p (total (dfe p)) (dfe p) = 0 := by simp [incidenceAt, dfe]
  have h0 : field p (dfe p) 0 = 0 := by
    rw [field_zero_eq, hpay, hinc]
    simp only [dfe, Matrix.cons_val_zero]
    field_simp
    ring
  have h1 : field p (dfe p) 1 = 0 := by simp [field_one_eq, dfe]
  have h2 : field p (dfe p) 2 = 0 := by simp [field_two_eq, dfe]
  have h3 : field p (dfe p) 3 = 0 := by
    rw [field_three_eq, hpay]
    simp only [dfe, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp
    ring
  ext i
  fin_cases i
  exacts [h0, h1, h2, h3]

theorem dfe_eq (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) :
    dfe p = ![2 * p.A / (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))), 0, 0,
      p.ϕ * p.A * (1 - tanh (p.k * p.α / 2)) /
        (p.d * (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))))] := by
  have hD := dfe_denom_pos (p := p) hd hϕ
  rw [vaccProb_neg_eq] at hD
  ext i
  fin_cases i <;> simp [dfe, vaccProb_neg_eq] <;> field_simp

-- `R₀ = β S₀* / ((A / d)^q (r + d))`.
theorem R0_eq_div (p : Params) : R0 p = p.β * dfe p 0 / ((p.A / p.d) ^ p.q * (p.r + p.d)) := by
  have hS : dfe p 0 = 2 * p.A / (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))) := by
    simp only [dfe, Matrix.cons_val_zero, vaccProb_neg_eq]
    rw [show p.d + p.ϕ * ((1 - tanh (p.k * p.α / 2)) / 2) =
      (2 * p.d + p.ϕ * (1 - tanh (p.k * p.α / 2))) / 2 by ring, div_div_eq_mul_div, mul_comm]
  rw [hS, R0, mul_div_assoc', div_div, mul_comm (2 * p.d + _)]
  ring

-- The next-generation method gives `R₀`: `ρ(F V⁻¹) = R₀`.
theorem ngm_R0_eq (hA : 0 < p.A) (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hβ : 0 ≤ p.β) (hr : 0 ≤ p.r) :
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 (ngmF p) (ngmV p) = R0 p := by
  have hS := dfe_zero_pos hA hd hϕ
  have hAd : 0 < p.A / p.d := div_pos hA hd
  rw [ngmF, ngmV, MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0_smul_one_of_nonneg
    (by positivity) (by linarith), R0_eq_div, div_div]

-- `F` is the derivative of the incidence `β S I / N^q` in `I` at `E₀`.
theorem hasDerivAt_incidence_dfe (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hA : 0 < p.A) :
    HasDerivAt (fun i => incidenceAt p (total (dfe p + Pi.single 1 i)) (dfe p + Pi.single 1 i))
      (ngmF p 0 0) 0 := by
  have hAd : 0 < p.A / p.d := div_pos hA hd
  have htot : ∀ i : ℝ, total (dfe p + Pi.single 1 i) = p.A / p.d + i := by
    intro i
    rw [← total_dfe (p := p) hd hϕ]
    simp [total]
    ring
  have hfun : (fun i => incidenceAt p (total (dfe p + Pi.single 1 i)) (dfe p + Pi.single 1 i)) =
      fun i => p.β * dfe p 0 * i / (p.A / p.d + i) ^ p.q := by
    funext i
    rw [htot, incidenceAt]
    simp [dfe]
  rw [hfun]
  have hden : HasDerivAt (fun i : ℝ => (p.A / p.d + i) ^ p.q)
      (1 * p.q * (p.A / p.d + 0) ^ (p.q - 1)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add (p.A / p.d)).rpow_const
      (Or.inl (by rw [add_zero]; exact hAd.ne'))
  have hnum : HasDerivAt (fun i : ℝ => p.β * dfe p 0 * i) (p.β * dfe p 0 * 1) 0 :=
    (hasDerivAt_id' (0 : ℝ)).const_mul _
  have h := hnum.fun_div hden (by rw [add_zero]; exact (rpow_pos_of_pos hAd _).ne')
  convert h using 1
  have hq : (p.A / p.d) ^ p.q ≠ 0 := (rpow_pos_of_pos hAd _).ne'
  simp [ngmF]
  field_simp

/-! ### Solutions: the total population and positive invariance -/

variable {T : ℝ} {x : ℝ → Fin 4 → ℝ}

private theorem IsSolutionOn.hasDerivAt_coord (hx : IsSolutionOn p T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) (i : Fin 4) : HasDerivAt (fun s => x s i) (field p (x t) i) t :=
  hasDerivAt_pi.1 (hx t ht) i

-- `N' = A - d N` along a solution.
theorem IsSolutionOn.hasDerivAt_total (hx : IsSolutionOn p T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => total (x s)) (p.A - p.d * total (x t)) t := by
  have h := (((hx.hasDerivAt_coord ht 0).add (hx.hasDerivAt_coord ht 1)).add
    (hx.hasDerivAt_coord ht 2)).add (hx.hasDerivAt_coord ht 3)
  rw [show field p (x t) 0 + field p (x t) 1 + field p (x t) 2 + field p (x t) 3 =
    p.A - p.d * total (x t) from sum_fieldAt p _ _] at h
  exact h

-- `N(t) = A / d + e^{-d t} (N(0) - A / d)` along a solution.
theorem IsSolutionOn.total_eq (hd : p.d ≠ 0) (hx : IsSolutionOn p T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    total (x t) = p.A / p.d + exp (-(p.d * t)) * (total (x 0) - p.A / p.d) := by
  set g : ℝ → ℝ := fun s => (total (x s) - p.A / p.d) * exp (p.d * s) with hg
  have hderiv : ∀ s ∈ Icc 0 T, HasDerivAt g 0 s := by
    intro s hs
    have h1 := (hx.hasDerivAt_total hs).sub_const (p.A / p.d)
    have h2 : HasDerivAt (fun s => exp (p.d * s)) (exp (p.d * s) * p.d) s := by
      simpa using ((hasDerivAt_id s).const_mul p.d).exp
    convert h1.mul h2 using 1
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs => (hderiv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hderiv s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  simp only [hg, mul_zero, exp_zero, mul_one] at hconst
  have he : exp (p.d * t) * exp (-(p.d * t)) = 1 := by rw [← exp_add]; simp
  calc total (x t)
      = p.A / p.d + (total (x t) - p.A / p.d) * (exp (p.d * t) * exp (-(p.d * t))) := by
        rw [he]; ring
    _ = p.A / p.d + exp (-(p.d * t)) * (total (x 0) - p.A / p.d) := by
        rw [← mul_assoc, hconst]; ring

private theorem total_formula_mem {N₀ A d t : ℝ} (ht : 0 ≤ t) (hd : 0 < d) :
    min N₀ (A / d) ≤ A / d + exp (-(d * t)) * (N₀ - A / d) ∧
      A / d + exp (-(d * t)) * (N₀ - A / d) ≤ max N₀ (A / d) := by
  have he0 : 0 < exp (-(d * t)) := exp_pos _
  have he1 : exp (-(d * t)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  rcases le_total N₀ (A / d) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith

private theorem IsSolutionOn.total_mem (hd : 0 < p.d) (hx : IsSolutionOn p T x) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    min (total (x 0)) (p.A / p.d) ≤ total (x t) ∧ total (x t) ≤ max (total (x 0)) (p.A / p.d) := by
  rw [hx.total_eq hd.ne' ht]
  exact total_formula_mem ht.1 hd

-- A barrier: if `-y' < K (-y)` wherever `y < 0`, then `y ≥ 0` is kept on `[0, T]`.
private theorem nonneg_of_barrier {y y' : ℝ → ℝ} {K : ℝ}
    (hy : ∀ t ∈ Icc 0 T, HasDerivAt y (y' t) t) (h0 : 0 ≤ y 0)
    (hK : ∀ t ∈ Ico 0 T, y t < 0 → -y' t < K * -y t) : ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  intro t ht
  by_contra hneg
  push Not at hneg
  set ε := -y t / (2 * exp (K * t)) with hε_def
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hb := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := T)
    (f := fun s => -y s) (f' := fun s => -y' s) (B := fun s => ε * exp (K * s))
    (B' := fun s => ε * (exp (K * s) * (K * 1)))
    (fun s hs => (hy s hs).neg)
    (fun s _ => (((hasDerivAt_id s).const_mul K).exp).const_mul ε)
    (by simp only [mul_zero, exp_zero, mul_one]; linarith)
    (fun s hs heq => by
      have hys : y s < 0 := by
        have : 0 < ε * exp (K * s) := by positivity
        linarith
      have := hK s hs hys
      rw [heq] at this
      linarith) t ht
  have hval : ε * exp (K * t) = -y t / 2 := by
    rw [hε_def]
    field_simp
  linarith

private theorem IsSolutionOn.S_nonneg (hA : 0 < p.A) (hx : IsSolutionOn p T x) (h0 : 0 ≤ x 0 0) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t 0 := by
  intro t ht
  have hb := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := T)
    (f := fun s => -x s 0) (f' := fun s => -field p (x s) 0) (B := fun _ => 0)
    (B' := fun _ => 0) (fun s hs => (hx.hasDerivAt_coord hs 0).neg)
    (fun s _ => hasDerivAt_const s (0 : ℝ)) (by linarith)
    (fun s _ heq => by
      have h : x s 0 = 0 := by linarith
      rw [field_zero_of_eq_zero p h]
      linarith) t ht
  linarith

-- Along a solution starting in `ℝ⁴₊`, `S ≤ C N` on `[0, T]` for some `C ≥ 0`. Near a start at
-- the origin this uses `S'(0) = A = N'(0)`.
private theorem IsSolutionOn.exists_S_le (hA : 0 < p.A) (hd : 0 < p.d) (hx : IsSolutionOn p T x)
    (h0 : ∀ i, 0 ≤ x 0 i) : ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, x t 0 ≤ C * total (x t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (fun s hs => (hx.hasDerivAt_coord hs 0).continuousAt.continuousWithinAt :
      ContinuousOn (fun s => x s 0) (Icc 0 T))
  have hSM : ∀ t ∈ Icc 0 T, x t 0 ≤ max M 0 := fun t ht =>
    (le_abs_self _).trans ((hM t ht).trans (le_max_left _ _))
  have hN0 : 0 ≤ total (x 0) := by simp only [total]; linarith [h0 0, h0 1, h0 2, h0 3]
  have hAd : 0 < p.A / p.d := div_pos hA hd
  rcases hN0.eq_or_lt with hz | hpos
  · rcases lt_or_ge T 0 with hT | hT
    · exact ⟨0, le_rfl, fun t ht => absurd (ht.1.trans ht.2) (not_le.2 hT)⟩
    have hx0 : ∀ i, x 0 i = 0 := by
      intro i
      simp only [total] at hz
      fin_cases i <;> simp <;> linarith [h0 0, h0 1, h0 2, h0 3]
    have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hg : HasDerivAt (fun s => 2 * total (x s) - x s 0)
        (2 * (p.A - p.d * total (x 0)) - field p (x 0) 0) 0 :=
      ((hx.hasDerivAt_total h0T).const_mul 2).sub (hx.hasDerivAt_coord h0T 0)
    rw [← hz, field_zero_of_eq_zero p (hx0 0)] at hg
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < slope (fun s => 2 * total (x s) - x s 0) 0 s :=
      ((hasDerivAt_iff_tendsto_slope.1 hg).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))).eventually
        (lt_mem_nhds (by linarith))
    obtain ⟨t₀, ht₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    have ht₀' : (0 : ℝ) < t₀ := ht₀
    have hsmall : ∀ s ∈ Ioo 0 t₀, x s 0 < 2 * total (x s) := by
      intro s hs
      have h := hsub hs
      simp only [slope_def_field, sub_zero] at h
      have h' := (div_pos_iff_of_pos_right hs.1).1 h
      rw [← hz, hx0 0] at h'
      linarith
    set m₁ := p.A / p.d * (1 - exp (-(p.d * (t₀ / 2)))) with hm₁
    have hm₁pos : 0 < m₁ := by
      have : exp (-(p.d * (t₀ / 2))) < 1 := exp_lt_one_iff.2 (by nlinarith)
      have : 0 < 1 - exp (-(p.d * (t₀ / 2))) := by linarith
      positivity
    refine ⟨max 2 (max M 0 / m₁), by positivity, fun t ht => ?_⟩
    have hNt := hx.total_eq hd.ne' ht
    rw [← hz] at hNt
    have hNt0 : 0 ≤ total (x t) := by
      have := (hx.total_mem hd ht).1
      rwa [← hz, min_eq_left hAd.le] at this
    rcases lt_or_ge t t₀ with htt | htt
    · rcases ht.1.eq_or_lt with h | h
      · subst h
        rw [hx0 0, ← hz]
        simp
      · calc x t 0 ≤ 2 * total (x t) := (hsmall t ⟨h, htt⟩).le
          _ ≤ max 2 (max M 0 / m₁) * total (x t) := by gcongr; exact le_max_left _ _
    · have hm : m₁ ≤ total (x t) := by
        rw [hNt, hm₁]
        have : exp (-(p.d * t)) ≤ exp (-(p.d * (t₀ / 2))) :=
          exp_le_exp.2 (by nlinarith)
        nlinarith
      calc x t 0 ≤ max M 0 := hSM t ht
        _ = max M 0 / m₁ * m₁ := by field_simp
        _ ≤ max 2 (max M 0 / m₁) * total (x t) := by
          gcongr
          exact le_max_right _ _
  · set m := min (total (x 0)) (p.A / p.d)
    have hm : 0 < m := lt_min hpos hAd
    refine ⟨max M 0 / m, by positivity, fun t ht => ?_⟩
    calc x t 0 ≤ max M 0 := hSM t ht
      _ = max M 0 / m * m := by field_simp
      _ ≤ max M 0 / m * total (x t) := by
        gcongr
        exact (hx.total_mem hd ht).1

private theorem rpow_le_max_one {y Y a : ℝ} (hy : 0 ≤ y) (hyY : y ≤ Y) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) : y ^ a ≤ max 1 Y := by
  rcases le_total y 1 with h | h
  · exact (rpow_le_one hy h ha0).trans (le_max_left _ _)
  · calc y ^ a ≤ y ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le h ha1
      _ = y := rpow_one y
      _ ≤ max 1 Y := hyY.trans (le_max_right _ _)

private theorem IsSolutionOn.I_nonneg (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q)
    (hq1 : p.q ≤ 1) (hx : IsSolutionOn p T x) (h0 : ∀ i, 0 ≤ x 0 i) :
    ∀ t ∈ Icc 0 T, 0 ≤ x t 1 := by
  have hS := hx.S_nonneg hA (h0 0)
  obtain ⟨C, hC0, hC⟩ := hx.exists_S_le hA hd h0
  have hN0 : 0 ≤ total (x 0) := by simp only [total]; linarith [h0 0, h0 1, h0 2, h0 3]
  have hAd : 0 < p.A / p.d := div_pos hA hd
  set Nmax := max (total (x 0)) (p.A / p.d)
  refine nonneg_of_barrier (K := |p.β| * C * max 1 Nmax + |p.r + p.d| + 1)
    (fun t ht => hx.hasDerivAt_coord ht 1) (h0 1) ?_
  intro s hs hneg
  have hs' := Ico_subset_Icc_self hs
  obtain ⟨hNlo, hNhi⟩ := hx.total_mem hd hs'
  have hNs : 0 ≤ total (x s) := (le_min hN0 hAd.le).trans hNlo
  have hterm : p.β * x s 0 / total (x s) ^ p.q ≤ |p.β| * C * max 1 Nmax := by
    rcases hNs.eq_or_lt with hz | hpos
    · have hS0 : x s 0 = 0 := le_antisymm (by simpa [← hz] using hC s hs') (hS s hs')
      rw [hS0, mul_zero, zero_div]
      positivity
    · calc p.β * x s 0 / total (x s) ^ p.q
          ≤ |p.β| * (C * total (x s)) / total (x s) ^ p.q := by
            refine div_le_div_of_nonneg_right ?_ (rpow_pos_of_pos hpos _).le
            calc p.β * x s 0 ≤ |p.β| * x s 0 :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (hS s hs')
              _ ≤ |p.β| * (C * total (x s)) :=
                  mul_le_mul_of_nonneg_left (hC s hs') (abs_nonneg _)
        _ = |p.β| * C * total (x s) ^ (1 - p.q) := by
            rw [rpow_sub hpos, rpow_one]
            ring
        _ ≤ |p.β| * C * max 1 Nmax := by
            gcongr
            exact rpow_le_max_one hNs hNhi (by linarith) (by linarith)
  have hc : p.β * x s 0 / total (x s) ^ p.q - (p.r + p.d) <
      |p.β| * C * max 1 Nmax + |p.r + p.d| + 1 := by
    have := neg_abs_le (p.r + p.d)
    linarith
  rw [field_one_eq]
  calc -((p.β * x s 0 / total (x s) ^ p.q - (p.r + p.d)) * x s 1)
      = (p.β * x s 0 / total (x s) ^ p.q - (p.r + p.d)) * -x s 1 := by ring
    _ < _ := mul_lt_mul_of_pos_right hc (by linarith)

private theorem IsSolutionOn.R_nonneg (hd : 0 < p.d) (hr : 0 ≤ p.r) (hx : IsSolutionOn p T x)
    (hI : ∀ t ∈ Icc 0 T, 0 ≤ x t 1) (h0 : 0 ≤ x 0 2) : ∀ t ∈ Icc 0 T, 0 ≤ x t 2 :=
  nonneg_of_barrier (K := 1) (fun t ht => hx.hasDerivAt_coord ht 2) h0 fun s hs hneg => by
    rw [field_two_eq]
    have h1 := mul_nonneg hr (hI s (Ico_subset_Icc_self hs))
    have h2 := mul_neg_of_pos_of_neg hd hneg
    linarith

private theorem IsSolutionOn.V_nonneg (hd : 0 < p.d) (hϕ : 0 ≤ p.ϕ) (hx : IsSolutionOn p T x)
    (hS : ∀ t ∈ Icc 0 T, 0 ≤ x t 0) (h0 : 0 ≤ x 0 3) : ∀ t ∈ Icc 0 T, 0 ≤ x t 3 :=
  nonneg_of_barrier (K := 1) (fun t ht => hx.hasDerivAt_coord ht 3) h0 fun s hs hneg => by
    rw [field_three_eq]
    have h1 : 0 ≤ x s 0 * (p.ϕ * vaccProb p.k (payoffAt p (total (x s)) (x s))) :=
      mul_nonneg (hS s (Ico_subset_Icc_self hs)) (mul_nonneg hϕ (vaccProb_pos _ _).le)
    have h2 := mul_neg_of_pos_of_neg hd hneg
    linarith

-- Solutions starting in `ℝ⁴₊` stay in `ℝ⁴₊`.
theorem IsSolutionOn.nonneg (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q) (hq1 : p.q ≤ 1)
    (hr : 0 ≤ p.r) (hϕ : 0 ≤ p.ϕ) (hx : IsSolutionOn p T x) (h0 : ∀ i, 0 ≤ x 0 i) :
    ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ x t i := by
  have hS := hx.S_nonneg hA (h0 0)
  have hI := hx.I_nonneg hA hd hq0 hq1 h0
  have hR := hx.R_nonneg hd hr hI (h0 2)
  have hV := hx.V_nonneg hd hϕ hS (h0 3)
  intro t ht i
  fin_cases i
  exacts [hS t ht, hI t ht, hR t ht, hV t ht]

-- `Γ` is positively invariant.
theorem IsSolutionOn.mem_region (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q) (hq1 : p.q ≤ 1)
    (hr : 0 ≤ p.r) (hϕ : 0 ≤ p.ϕ) (hx : IsSolutionOn p T x) (h0 : x 0 ∈ region p) :
    ∀ t ∈ Icc 0 T, x t ∈ region p := by
  intro t ht
  refine ⟨hx.nonneg hA hd hq0 hq1 hr hϕ h0.1 t ht, ?_⟩
  have := (hx.total_mem hd ht).2
  rwa [max_eq_right h0.2] at this

private theorem infDist_region_le (hA : 0 < p.A) (hd : 0 < p.d) {y : Fin 4 → ℝ}
    (hy : ∀ i, 0 ≤ y i) : Metric.infDist y (region p) ≤ max 0 (total y - p.A / p.d) := by
  have hAd : 0 < p.A / p.d := div_pos hA hd
  rcases le_or_gt (total y) (p.A / p.d) with h | h
  · rw [Metric.infDist_zero_of_mem (show y ∈ region p from ⟨hy, h⟩)]
    exact le_max_left _ _
  · set N := total y with hN
    have hNpos : 0 < N := hAd.trans h
    set c := p.A / p.d / N with hc
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 1 := (div_le_one hNpos).2 h.le
    have hz : c • y ∈ region p := by
      show (∀ i, 0 ≤ (c • y) i) ∧ total (c • y) ≤ p.A / p.d
      refine ⟨fun i => mul_nonneg hc0 (hy i), ?_⟩
      have : total (c • y) = c * N := by
        simp only [total, hN, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this, hc]
      field_simp
      rfl
    have hnorm : ‖y‖ ≤ N := by
      refine (pi_norm_le_iff_of_nonneg hNpos.le).2 fun i => ?_
      rw [Real.norm_of_nonneg (hy i)]
      simp only [hN, total]
      fin_cases i <;> simp <;> linarith [hy 0, hy 1, hy 2, hy 3]
    calc Metric.infDist y (region p) ≤ dist y (c • y) := Metric.infDist_le_dist_of_mem hz
      _ = (1 - c) * ‖y‖ := by
        rw [dist_eq_norm, show y - c • y = (1 - c) • y by rw [sub_smul, one_smul], norm_smul,
          Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 - c) * N := mul_le_mul_of_nonneg_left hnorm (by linarith)
      _ = N - p.A / p.d := by rw [hc]; field_simp
      _ ≤ max 0 (N - p.A / p.d) := le_max_right _ _

-- `Γ` attracts every forward solution starting in `ℝ⁴₊`.
theorem IsSolution.tendsto_infDist_region (hA : 0 < p.A) (hd : 0 < p.d) (hq0 : 0 ≤ p.q)
    (hq1 : p.q ≤ 1) (hr : 0 ≤ p.r) (hϕ : 0 ≤ p.ϕ) (hx : IsSolution p x) (h0 : ∀ i, 0 ≤ x 0 i) :
    Tendsto (fun t => Metric.infDist (x t) (region p)) atTop (𝓝 0) := by
  have hon : ∀ t, IsSolutionOn p t x := fun t s hs => hx s hs.1
  have hbound : ∀ t, 0 ≤ t → Metric.infDist (x t) (region p) ≤
      max 0 (exp (-(p.d * t)) * (total (x 0) - p.A / p.d)) := by
    intro t ht
    have hmem : t ∈ Icc 0 t := ⟨ht, le_rfl⟩
    have := infDist_region_le hA hd ((hon t).nonneg hA hd hq0 hq1 hr hϕ h0 t hmem)
    rwa [(hon t).total_eq hd.ne' hmem, add_sub_cancel_left] at this
  have hexp : Tendsto (fun t => exp (-(p.d * t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hd))
  have hlim : Tendsto (fun t => max 0 (exp (-(p.d * t)) * (total (x 0) - p.A / p.d))) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (0 : ℝ))).max
      (hexp.mul_const (total (x 0) - p.A / p.d))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => Metric.infDist_nonneg) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using hbound t ht

end Domains.Biology.Epidemiology.SIRVLogitVaccination