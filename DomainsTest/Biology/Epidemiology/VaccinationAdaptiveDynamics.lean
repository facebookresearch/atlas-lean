/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.VaccinationAdaptiveDynamics
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests for the adaptive dynamics of the vaccination game

Witnesses for the hypotheses of
`Domains.Biology.Epidemiology.VaccinationAdaptiveDynamics.equilibria_and_saddleNode_bifurcations`:

* `(1 - p)²`, a convex risk function with `p* = 1`; for `ε = 1` its equilibria stay above `2/5` for
  every `0 < r < 1`, so they do not tend to `0` as `r → 1`;
* `1 - (23/19) p + (64/19) p² - (60/19) p³`, with `p* = 1`, whose field for `r = 18/19`, `ε = 1`
  is `-(240/19) (P - 1/4) (P - 1/2) (P - 4/5)`: three non-degenerate equilibria, stable, unstable
  and stable, and for `r` near `18/19` still three, all non-degenerate;
* `1 - (12/7) p + (30/7) p² - (25/7) p³`, with `p* = 1` and `π'(2/5) = 0`: for `r = 27/35`, `2/5`
  is an equilibrium for every `ε`, and for `ε = 1` the point `7/10` is a fold at `r = 27/28`;
* `smoothTransition (1 - 2 p)`, a smooth risk function with `p* = 1/2`, which also satisfies the
  assumptions with `p* = 3/4`, although its equilibria all lie below `1/2`.
-/

public section

open Set
open scoped ContDiff
open Domains.Biology.Epidemiology.VaccinationAdaptiveDynamics

namespace DomainsTest.Biology.Epidemiology.VaccinationAdaptiveDynamics

/-- The payoff at a sample point: `E(1/2, 1/2) = -1/4 - 1/4` for `r = 1/2` and `π(p) = 1 - p`. -/
example : payoff (1 / 2) (fun p => 1 - p) (1 / 2) (1 / 2) = -1 / 2 := by
  norm_num [payoff]

/-! ### Cubic risk functions -/

-- The cubic `c₀ + c₁ p + c₂ p² + c₃ p³` has derivative `c₁ + 2 c₂ p + 3 c₃ p²` at every real `p`.
private lemma hasDerivAt_cubicPoly (c₀ c₁ c₂ c₃ p : ℝ) :
    HasDerivAt (fun p : ℝ => c₀ + c₁ * p + c₂ * p ^ 2 + c₃ * p ^ 3)
      (c₁ + 2 * c₂ * p + 3 * c₃ * p ^ 2) p := by
  refine HasDerivAt.congr_deriv ((((hasDerivAt_const p c₀).add
    ((hasDerivAt_id p).const_mul c₁)).add ((hasDerivAt_pow 2 p).const_mul c₂)).add
    ((hasDerivAt_pow 3 p).const_mul c₃)) ?_
  push_cast
  ring

-- Cubics are smooth.
private lemma contDiff_cubicPoly (c₀ c₁ c₂ c₃ : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ => c₀ + c₁ * p + c₂ * p ^ 2 + c₃ * p ^ 3) := by
  fun_prop

-- The derivative of a cubic.
private lemma deriv_cubicPoly (c₀ c₁ c₂ c₃ : ℝ) :
    deriv (fun p : ℝ => c₀ + c₁ * p + c₂ * p ^ 2 + c₃ * p ^ 3) =
      fun p => c₁ + 2 * c₂ * p + 3 * c₃ * p ^ 2 :=
  funext fun p => (hasDerivAt_cubicPoly c₀ c₁ c₂ c₃ p).deriv

-- A cubic with derivative `≤ 0` on `[0, 1]`, value `1` at `0` and `0` at `1` is a risk function
-- with `p* = 1`.
private lemma isRiskFunction_cubicPoly {c₀ c₁ c₂ c₃ : ℝ}
    (hd : ∀ p ∈ Icc (0 : ℝ) 1, c₁ + 2 * c₂ * p + 3 * c₃ * p ^ 2 ≤ 0) (h0 : c₀ = 1)
    (h1 : c₀ + c₁ + c₂ + c₃ = 0) :
    IsRiskFunction (fun p : ℝ => c₀ + c₁ * p + c₂ * p ^ 2 + c₃ * p ^ 3) 1 := by
  refine ⟨?_, by simp [h0], fun p hp => ?_, le_rfl⟩
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (contDiff_cubicPoly c₀ c₁ c₂ c₃).continuous.continuousOn
      ((contDiff_cubicPoly c₀ c₁ c₂ c₃).differentiable (by simp)).differentiableOn fun p hp => ?_
    rw [deriv_cubicPoly]
    exact hd p (interior_subset hp)
  · rw [show p = 1 from le_antisymm hp.2 hp.1]
    simpa using h1

/-! ### `π(p) = (1 - p)²`: a convex risk function -/

-- The function `(1 - p)²`, written as a cubic.
private noncomputable def piSq : ℝ → ℝ := fun p => 1 + (-2) * p + 1 * p ^ 2 + 0 * p ^ 3

-- `piSq` is `(1 - p)²`.
private lemma piSq_eq (p : ℝ) : piSq p = (1 - p) ^ 2 := by
  simp only [piSq]; ring

-- `piSq` is a risk function with `p* = 1`.
private lemma isRiskFunction_piSq : IsRiskFunction piSq 1 :=
  isRiskFunction_cubicPoly (fun p hp => by nlinarith [hp.2]) rfl (by norm_num)

-- `piSq` is smooth.
private lemma contDiff_piSq : ContDiff ℝ ∞ piSq := contDiff_cubicPoly _ _ _ _

-- `piSq` is convex on `[0, 1]`.
private lemma convexOn_piSq : ConvexOn ℝ (Icc 0 1) piSq := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, piSq_eq]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

-- The field of `piSq` is `(1 + 2 ε) (1 - P)² - r`.
private lemma adaptiveField_piSq (r ε P : ℝ) :
    adaptiveField r ε piSq P = (1 + 2 * ε) * (1 - P) ^ 2 - r := by
  rw [adaptiveField_eq r ε (contDiff_piSq.differentiable (by simp) P),
    show deriv piSq = _ from deriv_cubicPoly 1 (-2) 1 0]
  simp only [piSq]
  ring

/-- For `π(p) = (1 - p)²` and `ε = 1`, every equilibrium for every `0 < r < 1` exceeds `2/5`, so
the equilibria do not tend to `0` as `r → 1`. -/
example : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r 1 piSq P = 0 → 2 / 5 < P := by
  intro r hr P hP h
  rw [adaptiveField_piSq] at h
  nlinarith [hr.2, hP.2]

/-- For `π(p) = (1 - p)²`, `0 < r < 1` and `0 ≤ ε ≤ 1` there is exactly one equilibrium, and it is
stable. -/
example (r ε : ℝ) (hr : r ∈ Ioo 0 1) (hε : ε ∈ Icc 0 1) :
    ∃ P₀ ∈ Ioo 0 1, adaptiveField r ε piSq P₀ = 0 ∧
      (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε piSq P = 0 → P = P₀) ∧
      deriv (adaptiveField r ε piSq) P₀ < 0 := by
  obtain ⟨P₀, hP₀, h0, huniq, -, hneg, -⟩ :=
    ((equilibria_and_saddleNode_bifurcations isRiskFunction_piSq contDiff_piSq).2.1
      convexOn_piSq).1 r hr ε hε
  exact ⟨P₀, hP₀, h0, huniq, hneg⟩

/-- For `π(p) = (1 - p)²` and `ε = 1`, the equilibria stay above a positive bound for all
`0 < r < 1`, and for `r = 1/2`, at the fixed uptake of the equilibrium, not vaccinating pays
more. -/
example : (∃ P₁ > 0, ∀ r ∈ Ioo (0 : ℝ) 1, ∀ P ∈ Icc (0 : ℝ) 1,
      adaptiveField r 1 piSq P = 0 → P₁ < P) ∧
    ∀ P₀ ∈ Icc (0 : ℝ) 1, adaptiveField (1 / 2) 1 piSq P₀ = 0 →
      payoff (1 / 2) piSq P₀ P₀ < payoff (1 / 2) piSq 0 P₀ := by
  have h2 := (equilibria_and_saddleNode_bifurcations isRiskFunction_piSq contDiff_piSq).2.1
    convexOn_piSq
  refine ⟨?_, fun P₀ hP₀ h0 => ?_⟩
  · obtain ⟨P₁, hP₁, -, -, hiff, hlow, -⟩ := h2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩
    refine ⟨P₁, lt_of_le_of_ne hP₁.1 fun h => one_ne_zero (hiff.1 h.symm), hlow⟩
  · obtain ⟨Q, -, -, huniq, -, -, -, -, hlt, -⟩ :=
      h2.1 (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
    have := huniq P₀ hP₀ h0
    subst this
    exact hlt one_pos

/-! ### A non-convex cubic with three equilibria -/

-- The risk function `1 - (23/19) p + (64/19) p² - (60/19) p³`; its derivative
-- `-(180 p² - 128 p + 23) / 19` is negative.
private noncomputable def piCubic : ℝ → ℝ :=
  fun p => 1 + (-23 / 19) * p + (64 / 19) * p ^ 2 + (-60 / 19) * p ^ 3

-- `piCubic` is a risk function with `p* = 1`.
private lemma isRiskFunction_piCubic : IsRiskFunction piCubic 1 :=
  isRiskFunction_cubicPoly (fun p _ => by nlinarith [sq_nonneg (p - 16 / 45)]) rfl (by norm_num)

-- `piCubic` is smooth.
private lemma contDiff_piCubic : ContDiff ℝ ∞ piCubic := contDiff_cubicPoly _ _ _ _

-- For `r = 18/19` and `ε = 1`, the field of `piCubic` is
-- `24/19 - (174/19) P + (372/19) P² - (240/19) P³ = -(240/19) (P - 1/4) (P - 1/2) (P - 4/5)`.
private lemma adaptiveField_piCubic :
    adaptiveField (18 / 19) 1 piCubic =
      fun P => 24 / 19 + (-174 / 19) * P + (372 / 19) * P ^ 2 + (-240 / 19) * P ^ 3 := by
  rw [adaptiveField_eq_fun _ _ (contDiff_piCubic.differentiable (by simp)),
    show deriv piCubic = _ from deriv_cubicPoly _ _ _ _]
  funext P
  simp only [piCubic]
  ring

-- The factored form of that field.
private lemma adaptiveField_piCubic_factor (P : ℝ) :
    adaptiveField (18 / 19) 1 piCubic P =
      -(240 / 19) * (P - 1 / 4) * (P - 1 / 2) * (P - 4 / 5) := by
  rw [adaptiveField_piCubic]
  ring

-- The derivative of the field of `piCubic` for `r = 18/19` and `ε = 1`.
private lemma deriv_adaptiveField_piCubic :
    deriv (adaptiveField (18 / 19) 1 piCubic) =
      fun P => -174 / 19 + 2 * (372 / 19) * P + 3 * (-240 / 19) * P ^ 2 := by
  rw [adaptiveField_piCubic]
  exact deriv_cubicPoly _ _ _ _

-- For `r = 18/19` and `ε = 1`, the zeros in `[0, 1]` of the field of `piCubic` are `1/4`, `1/2`
-- and `4/5`.
private lemma zeros_piCubic :
    {P ∈ Icc (0 : ℝ) 1 | adaptiveField (18 / 19) 1 piCubic P = 0} = {1 / 4, 1 / 2, 4 / 5} := by
  ext P
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, adaptiveField_piCubic_factor]
  constructor
  · rintro ⟨-, h⟩
    have : (P - 1 / 4) * (P - 1 / 2) * (P - 4 / 5) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro (h | h | h) <;> subst h <;> norm_num

-- For `r = 18/19` and `ε = 1`, the field of `piCubic` has a nonzero derivative at each of its
-- zeros in `[0, 1]`.
private lemma nondegenerate_piCubic : ∀ P ∈ Icc (0 : ℝ) 1,
    adaptiveField (18 / 19) 1 piCubic P = 0 → deriv (adaptiveField (18 / 19) 1 piCubic) P ≠ 0 := by
  intro P _ h0
  rw [adaptiveField_piCubic_factor] at h0
  rw [deriv_adaptiveField_piCubic]
  have : (P - 1 / 4) * (P - 1 / 2) * (P - 4 / 5) = 0 := by nlinarith
  rcases mul_eq_zero.1 this with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [show P = 1 / 4 by linarith]; norm_num
    · rw [show P = 1 / 2 by linarith]; norm_num
  · rw [show P = 4 / 5 by linarith]; norm_num

/-- For `piCubic`, `r = 18/19` and `ε = 1`, the equilibria are `1/4`, `1/2` and `4/5`; the field
has negative derivative at `1/4` and `4/5` and positive derivative at `1/2`. -/
example : {P ∈ Icc (0 : ℝ) 1 | adaptiveField (18 / 19) 1 piCubic P = 0} = {1 / 4, 1 / 2, 4 / 5} ∧
    deriv (adaptiveField (18 / 19) 1 piCubic) (1 / 4) < 0 ∧
    0 < deriv (adaptiveField (18 / 19) 1 piCubic) (1 / 2) ∧
    deriv (adaptiveField (18 / 19) 1 piCubic) (4 / 5) < 0 :=
  ⟨zeros_piCubic, by rw [deriv_adaptiveField_piCubic]; norm_num,
    by rw [deriv_adaptiveField_piCubic]; norm_num, by rw [deriv_adaptiveField_piCubic]; norm_num⟩

/-- For `piCubic`, `r = 18/19` and `ε = 1` all equilibria are non-degenerate, so, by item 3 of the
theorem, their number is odd, and the equilibrium `1/2`, with exactly one equilibrium below it, is
unstable. -/
example : Odd {P ∈ Icc (0 : ℝ) 1 | adaptiveField (18 / 19) 1 piCubic P = 0}.ncard ∧
    0 < deriv (adaptiveField (18 / 19) 1 piCubic) (1 / 2) := by
  obtain ⟨-, hodd, halt⟩ := (equilibria_and_saddleNode_bifurcations isRiskFunction_piCubic
    contDiff_piCubic).2.2.1 (18 / 19) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_le_one, le_rfl⟩
    nondegenerate_piCubic
  refine ⟨hodd, ?_⟩
  have hbelow : {Q ∈ Icc (0 : ℝ) 1 | adaptiveField (18 / 19) 1 piCubic Q = 0 ∧ Q < 1 / 2} =
      {1 / 4} := by
    ext Q
    simp only [mem_ofPred_eq, mem_singleton_iff, adaptiveField_piCubic_factor]
    constructor
    · rintro ⟨-, h, hlt⟩
      have : (Q - 1 / 4) * (Q - 1 / 2) * (Q - 4 / 5) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · linarith
        · linarith
      · linarith
    · rintro rfl
      norm_num
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hz : adaptiveField (18 / 19) 1 piCubic (1 / 2) = 0 := by
    rw [adaptiveField_piCubic_factor]; norm_num
  have hiff := halt (1 / 2) h12 hz
  rw [hbelow, Set.ncard_singleton] at hiff
  rcases lt_trichotomy (deriv (adaptiveField (18 / 19) 1 piCubic) (1 / 2)) 0 with h | h | h
  · exact absurd (hiff.1 h) Nat.not_even_one
  · exact absurd h (nondegenerate_piCubic _ h12 hz)
  · exact h

/-- For `piCubic` and `ε = 1`, there is `η > 0` such that, for every real `r` with
`|r - 18/19| < η`, the field has exactly three zeros in `[0, 1]`, each with a nonzero derivative. -/
example : ∃ η > 0, ∀ r, |r - 18 / 19| < η →
    (∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r 1 piCubic P = 0 →
      deriv (adaptiveField r 1 piCubic) P ≠ 0) ∧
    {P ∈ Icc (0 : ℝ) 1 | adaptiveField r 1 piCubic P = 0}.ncard = 3 := by
  obtain ⟨η, hη, h⟩ := (equilibria_and_saddleNode_bifurcations isRiskFunction_piCubic
    contDiff_piCubic).2.2.2.2.2.1 1 ⟨zero_le_one, le_rfl⟩ (18 / 19) ⟨by norm_num, by norm_num⟩
    nondegenerate_piCubic
  refine ⟨η, hη, fun r hr => ⟨(h r hr).1, ?_⟩⟩
  rw [(h r hr).2, zeros_piCubic]
  exact Set.ncard_eq_three.2 ⟨1 / 4, 1 / 2, 4 / 5, by norm_num, by norm_num, by norm_num, rfl⟩

/-! ### A cubic with a flat point: a line in the diagram in `ε`, and a fold in `r` -/

-- The risk function `1 - (12/7) p + (30/7) p² - (25/7) p³`, with derivative `-(3/7) (5 p - 2)²`.
private noncomputable def piFlat : ℝ → ℝ :=
  fun p => 1 + (-12 / 7) * p + (30 / 7) * p ^ 2 + (-25 / 7) * p ^ 3

-- `piFlat` is a risk function with `p* = 1`.
private lemma isRiskFunction_piFlat : IsRiskFunction piFlat 1 :=
  isRiskFunction_cubicPoly (fun p _ => by nlinarith [sq_nonneg (5 * p - 2)]) rfl (by norm_num)

-- `piFlat` is smooth.
private lemma contDiff_piFlat : ContDiff ℝ ∞ piFlat := contDiff_cubicPoly _ _ _ _

/-- For `piFlat` and `r = 27/35`, the uptake `2/5`, where `π'` vanishes, is an equilibrium for
every `ε`: the diagram in `ε` contains the line `[0, 1] × {2/5}`, which is no graph over `P`. -/
example (ε : ℝ) : adaptiveField (27 / 35) ε piFlat (2 / 5) = 0 ∧ deriv piFlat (2 / 5) = 0 := by
  rw [adaptiveField_eq _ _ (contDiff_piFlat.differentiable (by simp) _),
    show deriv piFlat = _ from deriv_cubicPoly _ _ _ _]
  simp only [piFlat]
  constructor <;> ring

-- For `ε = 1`, the field of `piFlat` is `g(P) - r` with
-- `g(P) = 19/7 - 12 P + (165/7) P² - (100/7) P³`.
private lemma adaptiveField_piFlat (r : ℝ) :
    adaptiveField r 1 piFlat = fun P => 19 / 7 + (-12) * P + (165 / 7) * P ^ 2 +
      (-100 / 7) * P ^ 3 - r := by
  rw [adaptiveField_eq_fun _ _ (contDiff_piFlat.differentiable (by simp)),
    show deriv piFlat = _ from deriv_cubicPoly _ _ _ _]
  funext P
  simp only [piFlat]
  ring

/-- For `piFlat` and `ε = 1`, the uptake `7/10` is a fold at `r = 27/28`: an equilibrium where the
field has zero derivative and second derivative `-90/7`, so the saddle-node clause applies. -/
example : adaptiveField (27 / 28) 1 piFlat (7 / 10) = 0 ∧
    deriv (adaptiveField (27 / 28) 1 piFlat) (7 / 10) = 0 ∧
    deriv (deriv (adaptiveField (27 / 28) 1 piFlat)) (7 / 10) = -90 / 7 := by
  have hd : deriv (adaptiveField (27 / 28) 1 piFlat) =
      fun P => -12 + 2 * (165 / 7) * P + 3 * (-100 / 7) * P ^ 2 := by
    rw [adaptiveField_piFlat]
    funext P
    have := (hasDerivAt_cubicPoly (19 / 7) (-12) (165 / 7) (-100 / 7) P).sub_const (27 / 28 : ℝ)
    exact this.deriv
  have hdd : deriv (deriv (adaptiveField (27 / 28) 1 piFlat)) (7 / 10) = -90 / 7 := by
    rw [hd]
    have := hasDerivAt_cubicPoly (-12) (2 * (165 / 7)) (3 * (-100 / 7)) 0 (7 / 10)
    simp only [zero_mul, add_zero] at this
    rw [this.deriv]
    norm_num
  refine ⟨?_, ?_, hdd⟩
  · rw [adaptiveField_piFlat]; norm_num
  · rw [hd]; norm_num

/-! ### A smooth risk function with `p* < 1` -/

-- The smooth risk function `smoothTransition (1 - 2 p)`, equal to `1` at `0` and to `0` from `1/2`.
private noncomputable def piSmooth : ℝ → ℝ := fun p => Real.smoothTransition (1 - 2 * p)

-- `piSmooth` is a risk function for every `p* ∈ [1/2, 1]`.
private lemma isRiskFunction_piSmooth {pstar : ℝ} (h1 : 1 / 2 ≤ pstar) (h2 : pstar ≤ 1) :
    IsRiskFunction piSmooth pstar := by
  refine ⟨fun x _ y _ hxy => Real.smoothTransition.monotone (by linarith),
    by simp [piSmooth], fun p hp => Real.smoothTransition.zero_of_nonpos (by linarith [hp.1]),
    h2⟩

-- `piSmooth` is smooth.
private lemma contDiff_piSmooth : ContDiff ℝ ∞ piSmooth :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

/-- For `piSmooth`, every equilibrium for `0 < r < 1` and `0 ≤ ε ≤ 1` lies in `(0, 1/2)`, although
the assumptions also hold with `p* = 3/4`: the limit `p*` as `r → 0` needs `π > 0` on `[0, p*)`. -/
example : IsRiskFunction piSmooth (3 / 4) ∧ ∀ r ∈ Ioo (0 : ℝ) 1, ∀ ε ∈ Icc (0 : ℝ) 1,
    ∀ P ∈ Icc (0 : ℝ) 1, adaptiveField r ε piSmooth P = 0 → P ∈ Ioo 0 (1 / 2) :=
  ⟨isRiskFunction_piSmooth (by norm_num) (by norm_num), fun r hr ε hε =>
    ((equilibria_and_saddleNode_bifurcations
      (isRiskFunction_piSmooth le_rfl (by norm_num)) contDiff_piSmooth).1 r hr ε hε).2⟩

end DomainsTest.Biology.Epidemiology.VaccinationAdaptiveDynamics
