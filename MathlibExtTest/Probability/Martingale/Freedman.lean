/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.Freedman
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Freedman's bound on an eight-atom martingale with a random variance budget -/

noncomputable section
namespace MathlibExtTest.Freedman
open MeasureTheory MeasureTheory.Freedman Finset Real Filter
open scoped ProbabilityTheory ENNReal

private abbrev Ω := Fin 2 × Fin 4
private abbrev U (k : ℕ) := Measure.uniformOfFinset (univ : Finset (Fin k))
private instance (k : ℕ) [NeZero k] : IsProbabilityMeasure (U k) := by
  constructor; rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, filter_true, card_univ, Fintype.card_fin]
  exact ENNReal.div_self (by exact_mod_cast NeZero.ne k) (by simp)
private abbrev μ := (U 2).prod (U 4)
private abbrev B : MeasurableSpace Ω := MeasurableSpace.comap Prod.fst inferInstance
private def ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq n := if n = 0 then ⊥ else if n = 1 then B else inferInstance
  mono' := by
    intro i j hij; dsimp only
    split_ifs <;> first | exact bot_le | exact le_rfl | exact measurable_fst.comap_le | omega
  le' := by
    intro i; split_ifs <;> first | exact bot_le | exact le_rfl | exact measurable_fst.comap_le
private def S (a : Fin 2) : ℝ := if a = 0 then 1 else - 1
private def D (a : Fin 2) (j : Fin 4) : ℝ := if a = 0 then (if j = 0 then - 3 else 1) else 0
private def M : ℕ → Ω → ℝ
  | 0, _ => 0
  | 1, w => S w.1
  | _ + 2, w => S w.1 + D w.1 w.2

private lemma avg {k : ℕ} [NeZero k] (f : Fin k → ℝ) : (∫ x, f x ∂U k) = ∑ x, (k : ℝ)⁻¹ * f x := by
  rw [integral_fintype Integrable.of_finite]; simp [measureReal_def]
private lemma atom (w : Ω) : μ {w} ≠ 0 := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod]; norm_num [U]
private lemma fibre (f : Ω → ℝ) : μ[f | B] = fun w ↦ ∫ j, f (w.1, j) ∂U 4 := by
  let g (i : Fin 2) := ∫ j, f (i, j) ∂U 4
  have ae : (fun w : Ω ↦ g w.1) =ᵐ[μ] μ[f | B] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le Integrable.of_finite
    · intro _ _ _; exact Integrable.of_finite.integrableOn
    · rintro s ⟨T, hT, rfl⟩ _
      have eq : Prod.fst ⁻¹' T = T ×ˢ (Set.univ : Set (Fin 4)) := by ext; simp
      rw [eq, setIntegral_prod _ Integrable.of_finite.integrableOn,
        setIntegral_prod _ Integrable.of_finite.integrableOn]; simp [g]
    · apply StronglyMeasurable.aestronglyMeasurable
      exact ((measurable_of_finite g).comp (comap_measurable Prod.fst)).stronglyMeasurable
  exact funext fun w ↦ (ae_iff_of_countable.mp ae w (atom w)).symm

private lemma adapted : StronglyAdapted ℱ M := by
  intro n; match n with
  | 0 => exact stronglyMeasurable_const
  | 1 => exact ((measurable_of_finite S).comp (comap_measurable Prod.fst)).stronglyMeasurable
  | k + 2 => exact (show StronglyMeasurable (M (k + 2)) from
      (measurable_of_finite _).stronglyMeasurable)
private lemma mart : Martingale M ℱ μ := by
  apply martingale_nat adapted (fun _ ↦ Integrable.of_finite); intro n
  cases n with
  | zero =>
    change _ =ᵐ[μ] μ[(fun w : Ω ↦ S w.1) | ⊥]
    rw [condExp_bot, integral_prod _ Integrable.of_finite]
    simp [avg, S, Fin.sum_univ_succ]; rfl
  | succ n => cases n with
    | zero =>
      change M 1 =ᵐ[μ] μ[M 2 | B]; rw [fibre]; apply ae_of_all
      rintro ⟨i, j⟩; fin_cases i <;> norm_num [avg, M, S, D, Fin.sum_univ_succ]
    | succ k =>
      rw [show M (k + 1 + 1 + 1) = M (k + 1 + 1) from rfl,
        condExp_of_stronglyMeasurable (ℱ.le _) (adapted _) Integrable.of_finite]
private lemma upper (n) : ∀ᵐ w ∂μ, M (n + 1) w - M n w ≤ 1 := by
  apply ae_of_all; rintro ⟨i, j⟩; cases n with
  | zero => fin_cases i <;> norm_num [M, S]
  | succ n => cases n with
    | zero => fin_cases i <;> fin_cases j <;> norm_num [M, S, D]
    | succ k => simp [M]

private abbrev V := predictableQuadraticVariation μ ℱ M
private lemma bracket₁ (w : Ω) : V 1 w = 1 := by
  simp only [V, predictableQuadraticVariation, sum_range_one]
  change μ[(fun z : Ω ↦ (S z.1 - 0) ^ 2) | ⊥] w = 1
  rw [condExp_bot, integral_prod _ Integrable.of_finite]; norm_num [avg, S, Fin.sum_univ_succ]
private lemma bracket₂ (w : Ω) : V 2 w = if w.1 = 0 then 4 else 1 := by
  change (∑ i ∈ range (1 + 1), (μ[(fun z ↦ (M (i + 1) z - M i z) ^ 2) | ℱ i]) w) = _
  rw [sum_range_succ]; change V 1 w + μ[(fun z : Ω ↦ (M 2 z - M 1 z) ^ 2) | B] w = _
  rw [bracket₁, fibre]; obtain ⟨i, j⟩ := w
  fin_cases i <;> norm_num [avg, M, S, D, Fin.sum_univ_succ]
private lemma flat (k : ℕ) (w : Ω) : V (k + 2) w = V 2 w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (∑ i ∈ range ((k + 2) + 1), (μ[(fun z ↦ (M (i + 1) z - M i z) ^ 2) | ℱ i]) w) = _
    rw [sum_range_succ]; change V (k + 2) w + _ = _; rw [ih]; simp [M]

-- A positive first jump crosses at time one, while the later bracket on that entire
-- branch is four. Replacing the bracket at the crossing by the terminal bracket loses it.
example : μ.real (crossing μ ℱ M 1 1) = 1 / 2 ∧ μ.real (crossing μ ℱ M 2 3) = 0 ∧
    μ.real (crossing μ ℱ M 2 4) = 3 / 8 := by
  let A := ({0} : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin 4))
  let H := ({0} : Set (Fin 2)) ×ˢ ({0} : Set (Fin 4))ᶜ
  have cases_time {x v : ℝ} (hx : 0 < x) (w : Ω) : w ∈ crossing μ ℱ M x v ↔
      (x ≤ S w.1 ∧ 1 ≤ v) ∨ (x ≤ S w.1 + D w.1 w.2 ∧ (if w.1 = 0 then 4 else 1) ≤ v) := by
    constructor
    · rintro ⟨k, hk, hv⟩; cases k with
      | zero => exact False.elim (by simp [M, not_le.mpr hx] at hk)
      | succ k => cases k with
        | zero => exact Or.inl ⟨by simpa [M] using hk, bracket₁ w ▸ hv⟩
        | succ k =>
          exact Or.inr ⟨by simpa [M] using hk,
            by change V (k + 2) w ≤ v at hv; rwa [flat, bracket₂] at hv⟩
    · rintro (⟨h, b⟩|⟨h, b⟩)
      · exact ⟨1, by simpa [M] using h, by rwa [← bracket₁ w] at b⟩
      · exact ⟨2, by simpa [M] using h, by rwa [← bracket₂ w] at b⟩
  have ea : crossing μ ℱ M 1 1 = A := by
    ext ⟨i, j⟩; rw [cases_time (by norm_num)]
    fin_cases i <;> fin_cases j <;> norm_num [A, S, D]
  have eb : crossing μ ℱ M 2 3 = ∅ := by
    ext ⟨i, j⟩; rw [cases_time (by norm_num)]
    fin_cases i <;> fin_cases j <;> norm_num [S, D]
  have ec : crossing μ ℱ M 2 4 = H := by
    ext ⟨i, j⟩; rw [cases_time (by norm_num)]
    fin_cases i <;> fin_cases j <;> norm_num [H, S, D]
  rw [ea, eb, ec]; simp only [A, H, measureReal_empty, measureReal_prod_prod,
    probReal_univ, mul_one, probReal_compl_eq_one_sub (measurableSet_singleton _)]
  norm_num [measureReal_def, U]

-- The upward cap is one although the negative jump is minus three. Here the optimized
-- bound uses log(3/2); the looser scalar Freedman bound has exponent -3/7.
example : μ.real (crossing μ ℱ M 2 4) ≤ exp (-(4 : ℝ) * InformationTheory.klFun (3 / 2)) ∧
    μ.real (crossing μ ℱ M 2 4) ≤ exp (-3 / 7) := by
  have sq (n) : MemLp (M (n + 1) - M n) 2 μ :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).mpr
      Integrable.of_finite
  have a := crossing_bennett mart.supermartingale sq zero_lt_one upper (x := 2) (v := 4)
    (by norm_num) (by norm_num)
  have b := crossing_freedman mart.supermartingale sq zero_lt_one upper (x := 2) (v := 4)
    (by norm_num) (by norm_num)
  constructor <;> norm_num at * <;> assumption

-- Replacing the one-sided cap by an absolute cap of one would rule this example out.
example : ¬ (∀ᵐ w ∂μ, |M 2 w - M 1 w| ≤ 1) := by
  intro h; have bad := ae_iff_of_countable.mp h (0, 0) (atom _)
  norm_num [M, S, D] at bad

-- At horizon two the valid Azuma jump ranges are 1 and 3. With budget four there is
-- no probability of overrunning; even the relaxed Freedman bound beats Azuma's here.
example : μ.real {w | 2 ≤ M 2 w - M 0 w} ≤
    min (exp (-1 / 5)) (exp (-(4 : ℝ) * InformationTheory.klFun (3 / 2))) ∧
      exp (-3 / 7) < exp (-1 / 5) := by
  let c (i : ℕ) : ℝ := if i = 1 then 1 else 3
  have ha (i : ℕ) (hi : i ∈ Icc 1 2) : ∀ᵐ w ∂μ, |M i w - M (i - 1) w| ≤ c i := by
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hi
    apply ae_of_all; rintro ⟨a, j⟩
    interval_cases i <;> fin_cases a <;> fin_cases j <;> norm_num [c, M, S, D]
  have h := terminal_azuma_bennett mart 2 c (b := 1) (x := 2) (v := 4)
    (by norm_num) (by norm_num) (by norm_num) (fun k _ ↦ upper k) ha
  have empty : {w | 4 < predictableQuadraticVariation μ ℱ M 2 w} = ∅ := by
    ext w; change 4 < V 2 w ↔ False; rw [bracket₂]; split_ifs <;> norm_num
  rw [empty, measureReal_empty, add_zero, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide] at h
  constructor
  · convert h using 1; norm_num [c]
  · apply exp_lt_exp.mpr; norm_num

-- Square-integrable bounded jumps alone do not give the tilt bound. The deterministic
-- process Mₙ = n has upward drift and reaches gain 1 at bracket 1 with probability one.
example :
    let X := fun (n : ℕ) (_ : Ω) ↦ (n : ℝ)
    μ.real (crossing μ ℱ X 1 1) = 1 ∧ exp (-1 + coefficient 1 1) < 1 := by
  intro X
  have e : crossing μ ℱ X 1 1 = Set.univ := by
    apply Set.eq_univ_of_forall; intro w; refine ⟨1, by norm_num [X], ?_⟩
    simp [predictableQuadraticVariation, X, condExp_const (ℱ.le 0)]
  refine ⟨by rw [e, probReal_univ], exp_lt_one_iff.mpr ?_⟩
  norm_num [coefficient]; linarith [Real.exp_one_lt_three]

end MathlibExtTest.Freedman
