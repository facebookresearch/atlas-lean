/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Sensitive-resistant model with drug-induced resistance

Greene, Gevertz and Sontag's nondimensionalized model of a tumour made of drug-sensitive cells
`S` and resistant cells `R`, measured as fractions of their joint carrying capacity, with time
scaled by the growth rate of the sensitive cells. Under an effective drug dose `u(t)`,

* `Ṡ = (1 - (S + R)) S - (ε + α u(t)) S - d u(t) S`,
* `Ṙ = p_r (1 - (S + R)) R + (ε + α u(t)) S`,

where `ε` is the spontaneous resistance rate, `α` the induction rate, `d` the cytotoxicity
against sensitive cells and `p_r` the relative growth rate of resistant cells. A solution is a
Carathéodory solution on `[0, ∞)`: a pair of functions continuous on `[0, ∞)` that satisfies the
integral form of the system there.

## Main definitions

* `Params` and `Params.Admissible`, the sign conditions `ε > 0`, `α ≥ 0`, `d ≥ 0`, `p_r > 0`.
* `fieldS` and `fieldR`, the two right-hand sides, and `triangle`, the region
  `T = {(S, R) | S ≥ 0, R ≥ 0, S + R ≤ 1}`.
* `IsDose umax u`: `u` is measurable and `0 ≤ u(t) ≤ umax` for every `t ≥ 0`.
* `IsSolution p u S₀ R₀ S R`: the integral form of the system on `[0, ∞)`.
* `solutionPair`, `volumeDeriv` and `observations`: a chosen solution, the derivatives within
  `[0, ∞)` at `t = 0` of the tumour volume `V = S + R`, and the eight volume derivatives of the
  identifiability experiment, taken from the initial state `(S₀, 0)` under the controls `u ≡ 0`,
  `u ≡ 1`, `u ≡ 2` and `u(t) = t`.

## Main results

Let the parameters be admissible.

* `exists_unique_solution`: for every dose `u` with `IsDose umax u` and every initial state in
  `T`, a solution exists, any two solutions agree at every `t ≥ 0`, and every solution stays in
  `T`.
* `isSolution_zero` and `isSolution_resistant`: `(0, 0)` and `(0, 1)` are equilibria for every
  control, for all parameter values.
* `tendsto_resistant`: for every such dose and every initial state in `T` other than `(0, 0)`,
  every solution tends to `(0, 1)`.
* `observations_eq`: for `0 ≤ S₀ ≤ 1`, the eight observations are explicit polynomials in `S₀`,
  `ε`, `α`, `d` and `p_r`.
* `identifiable`: for two admissible parameter sets `p` and `q` with `d > 0` for `p`, and initial
  sensitive fractions `S₀` and `S₀'` in `(0, 1)`, equal observations force `p = q` and
  `S₀ = S₀'`.
* `sensitiveResistant_main`: the results of the four previous items, combined.

## References

* J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
  spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
  Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087:
  Eqs. (1)–(5) and (7); Appendix, Eqs. (A1)–(A3), Theorems 1 and 2, and "Theoretical
  identifiability", Eqs. (A13)–(A17).
-/

open MeasureTheory Set Filter Topology

@[expose] public section

namespace Domains.Biology.CancerGenomics.InducedDrugResistance

/-- **Parameters of the sensitive-resistant model.** The spontaneous resistance rate `ε`, the
induction rate `α`, the cytotoxicity `d` against sensitive cells and the relative growth rate `p_r`
of resistant cells, in units where the joint carrying capacity and the growth rate of sensitive
cells are `1`. All real values are allowed; `Params.Admissible` records the sign conditions.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Eqs. (1)–(3) and (5). -/
@[ext]
structure Params where
  /-- The spontaneous resistance rate `ε`. -/
  ε : ℝ
  /-- The induction rate `α`. -/
  α : ℝ
  /-- The cytotoxicity `d` against sensitive cells. -/
  d : ℝ
  /-- The relative resistant growth rate `p_r`. -/
  pr : ℝ

/-- **Admissible parameters of the resistance model.** The conditions `ε > 0`, `α ≥ 0`, `d ≥ 0`
and `p_r > 0`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Materials and Methods, after Eqs. (2) and (5), and Appendix, "Theoretical identifiability". -/
def Params.Admissible (p : Params) : Prop :=
  0 < p.ε ∧ 0 ≤ p.α ∧ 0 ≤ p.d ∧ 0 < p.pr

/-- **Growth rate of the sensitive cells.** At dose value `u` and state `(S, R)`,
`fieldS p u S R = (1 - (S + R)) S - (ε + α u) S - d u S`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Eqs. (4) and (A1). -/
def fieldS (p : Params) (u S R : ℝ) : ℝ :=
  (1 - (S + R)) * S - (p.ε + p.α * u) * S - p.d * u * S

/-- **Growth rate of the resistant cells.** At dose value `u` and state `(S, R)`,
`fieldR p u S R = p_r (1 - (S + R)) R + (ε + α u) S`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Eqs. (5) and (A2). -/
def fieldR (p : Params) (u S R : ℝ) : ℝ :=
  p.pr * (1 - (S + R)) * R + (p.ε + p.α * u) * S

/-- **Triangle of physical tumour states.** The set
`T = {(S, R) | S ≥ 0, R ≥ 0, S + R ≤ 1}`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Eq. (A3). -/
def triangle : Set (ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}

/-- **Bounded measurable dose.** `IsDose umax u` holds when `u : ℝ → ℝ` is measurable and
`0 ≤ u(t) ≤ umax` for every `t ≥ 0`; the values of `u` for `t < 0` are unconstrained.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Appendix, Theorems 1 and 2. -/
def IsDose (umax : ℝ) (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ ∀ t, 0 ≤ t → 0 ≤ u t ∧ u t ≤ umax

/-- **Carathéodory solution of the resistance model.** `IsSolution p u S₀ R₀ S R` holds when
`S` and `R` are continuous on `[0, ∞)` and, for every `t ≥ 0`,
`S(t) = S₀ + ∫₀ᵗ fieldS p (u s) (S s) (R s) ds` and
`R(t) = R₀ + ∫₀ᵗ fieldR p (u s) (S s) (R s) ds`.
The integrals are Bochner integrals, which are `0` for non-integrable integrands, and the values
of `S` and `R` for `t < 0` are unconstrained.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Eqs. (A1)–(A2) with the initial condition of Appendix, Theorem 1. -/
def IsSolution (p : Params) (u : ℝ → ℝ) (S₀ R₀ : ℝ) (S R : ℝ → ℝ) : Prop :=
  ContinuousOn S (Ici 0) ∧ ContinuousOn R (Ici 0) ∧
    ∀ t, 0 ≤ t → S t = S₀ + (∫ s in (0 : ℝ)..t, fieldS p (u s) (S s) (R s)) ∧
      R t = R₀ + (∫ s in (0 : ℝ)..t, fieldR p (u s) (S s) (R s))

/-! ### Lipschitz bounds -/

private def lipConst (p : Params) (K U : ℝ) : ℝ :=
  1 + 2 * |p.ε| + 2 * |p.α| * U + |p.d| * U + 4 * K + |p.pr| + 4 * |p.pr| * K

private theorem abs_mul_le_of_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) :
    |x * y| ≤ X * Y := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem lipConst_nonneg (p : Params) {K U : ℝ} (hK : 0 ≤ K) (hU : 0 ≤ U) :
    0 ≤ lipConst p K U := by
  unfold lipConst
  positivity

private theorem field_lipschitz (p : Params) {K U v a b a' b' : ℝ}
    (hv : |v| ≤ U) (ha : |a| ≤ K) (hb : |b| ≤ K) (ha' : |a'| ≤ K) (hb' : |b'| ≤ K) :
    |fieldS p v a b - fieldS p v a' b'| + |fieldR p v a b - fieldR p v a' b'| ≤
      lipConst p K U * (|a - a'| + |b - b'|) := by
  have hK : 0 ≤ K := (abs_nonneg _).trans ha
  have hU : 0 ≤ U := (abs_nonneg _).trans hv
  have hS : fieldS p v a b - fieldS p v a' b' =
      (1 - p.ε - p.α * v - p.d * v - a - a' - b) * (a - a') + (-a') * (b - b') := by
    unfold fieldS; ring
  have hR : fieldR p v a b - fieldR p v a' b' =
      (p.ε + p.α * v - p.pr * b) * (a - a') +
        (p.pr - p.pr * a' - p.pr * b - p.pr * b') * (b - b') := by
    unfold fieldR; ring
  have e1 := abs_le.mp (abs_mul_le_of_le (le_refl |p.α|) hv)
  have e2 := abs_le.mp (abs_mul_le_of_le (le_refl |p.d|) hv)
  have e3 := abs_le.mp (abs_mul_le_of_le (le_refl |p.pr|) hb)
  have e4 := abs_le.mp (abs_mul_le_of_le (le_refl |p.pr|) ha')
  have e5 := abs_le.mp (abs_mul_le_of_le (le_refl |p.pr|) hb')
  have ea := abs_le.mp ha
  have eb := abs_le.mp hb
  have ea' := abs_le.mp ha'
  have eε := abs_le.mp (le_refl |p.ε|)
  have epr := abs_le.mp (le_refl |p.pr|)
  have hA : |1 - p.ε - p.α * v - p.d * v - a - a' - b| ≤
      1 + |p.ε| + |p.α| * U + |p.d| * U + 3 * K := by
    rw [abs_le]; constructor <;> linarith
  have hB : |-a'| ≤ K := by rw [abs_neg]; exact ha'
  have hC : |p.ε + p.α * v - p.pr * b| ≤ |p.ε| + |p.α| * U + |p.pr| * K := by
    rw [abs_le]; constructor <;> linarith
  have hD : |p.pr - p.pr * a' - p.pr * b - p.pr * b'| ≤ |p.pr| + 3 * (|p.pr| * K) := by
    rw [abs_le]; constructor <;> linarith
  have n1 : 0 ≤ |p.α| * U := by positivity
  have n2 : 0 ≤ |p.d| * U := by positivity
  have n3 : 0 ≤ |p.pr| * K := by positivity
  rw [hS, hR]
  calc |(1 - p.ε - p.α * v - p.d * v - a - a' - b) * (a - a') + (-a') * (b - b')| +
        |(p.ε + p.α * v - p.pr * b) * (a - a') +
          (p.pr - p.pr * a' - p.pr * b - p.pr * b') * (b - b')|
      ≤ (|1 - p.ε - p.α * v - p.d * v - a - a' - b| * |a - a'| + |-a'| * |b - b'|) +
        (|p.ε + p.α * v - p.pr * b| * |a - a'| +
          |p.pr - p.pr * a' - p.pr * b - p.pr * b'| * |b - b'|) := by
        gcongr <;> (refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul])
    _ = (|1 - p.ε - p.α * v - p.d * v - a - a' - b| + |p.ε + p.α * v - p.pr * b|) * |a - a'| +
        (|-a'| + |p.pr - p.pr * a' - p.pr * b - p.pr * b'|) * |b - b'| := by ring
    _ ≤ lipConst p K U * |a - a'| + lipConst p K U * |b - b'| := by
        gcongr
        · unfold lipConst; linarith
        · unfold lipConst; linarith
    _ = lipConst p K U * (|a - a'| + |b - b'|) := by ring

/-! ### Carathéodory–Picard existence -/

private theorem picard_ii {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E)
    (hmeas : ∀ y : ℝ → E, Continuous y → AEStronglyMeasurable (fun s => f s (y s)))
    (hlip : ∀ R : ℝ, ∃ L : NNReal, ∀ s, |s - t₀| ≤ R → LipschitzWith L (f s))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ s, |s - t₀| ≤ R → ‖f s x₀‖ ≤ M)
    (y : ℝ → E) (hy : Continuous y) (a b : ℝ) :
    IntervalIntegrable (fun s => f s (y s)) volume a b := by
  obtain ⟨L, hL⟩ := hlip (|a - t₀| + |b - t₀|)
  obtain ⟨M, hM⟩ := hbd (|a - t₀| + |b - t₀|)
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hy.continuousOn
  refine IntegrableOn.intervalIntegrable
    (Measure.integrableOn_of_bounded (M := M + L * (K + ‖x₀‖))
      isCompact_uIcc.measure_lt_top.ne (hmeas y hy) ?_)
  refine (ae_restrict_mem measurableSet_uIcc).mono fun s hs => ?_
  have hsR : |s - t₀| ≤ |a - t₀| + |b - t₀| := by
    have hsub : uIcc a b ⊆ Icc (t₀ - (|a - t₀| + |b - t₀|)) (t₀ + (|a - t₀| + |b - t₀|)) := by
      apply uIcc_subset_Icc
      · constructor <;> linarith [neg_abs_le (a - t₀), le_abs_self (a - t₀), abs_nonneg (b - t₀)]
      · constructor <;> linarith [neg_abs_le (b - t₀), le_abs_self (b - t₀), abs_nonneg (a - t₀)]
    have h := hsub hs
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have h1 : ‖f s (y s) - f s x₀‖ ≤ L * (K + ‖x₀‖) := by
    rw [← dist_eq_norm]
    calc dist (f s (y s)) (f s x₀) ≤ L * dist (y s) x₀ := (hL s hsR).dist_le_mul _ _
      _ ≤ L * (K + ‖x₀‖) := by
        gcongr
        exact (dist_le_norm_add_norm _ _).trans (by linarith [hK s hs])
  calc ‖f s (y s)‖ ≤ ‖f s x₀‖ + ‖f s (y s) - f s x₀‖ := norm_le_insert' _ _
    _ ≤ M + L * (K + ‖x₀‖) := add_le_add (hM s hsR) h1

private theorem picard_integral_majorant (t₀ t C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ∫ s in Set.uIoc t₀ t, C * |s - t₀| ^ n / (Nat.factorial n : ℝ) =
      C * |t - t₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hnonneg : 0 ≤ ∫ s in Set.uIoc t₀ t,
      C * |s - t₀| ^ n / (Nat.factorial n : ℝ) := by
    apply MeasureTheory.integral_nonneg
    intro s
    positivity
  rw [← abs_of_nonneg hnonneg, ← intervalIntegral.abs_intervalIntegral_eq,
    intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, abs_div, abs_mul, abs_of_nonneg hC,
    intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc]
  rw [abs_of_nonneg (by positivity :
    0 ≤ |t - t₀| ^ (n + 1) / (n + 1 : ℝ)),
    Nat.abs_cast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem picard_majorant_summable (M K R : ℝ) :
    Summable (fun n => M * R * (K * R) ^ n / (Nat.factorial n : ℝ)) := by
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial (K * R)).mul_left (M * R)

private theorem picard_estimate_le_majorant
    (M K R r : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R) (hr : |r| ≤ R) (n : ℕ) :
    M * K ^ n * |r| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
      M * R * (K * R) ^ n / (Nat.factorial n : ℝ) := by
  calc
    M * K ^ n * |r| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
        M * K ^ n * R ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      gcongr
    _ ≤ M * K ^ n * R ^ (n + 1) / (Nat.factorial n : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    _ = M * R * (K * R) ^ n / (Nat.factorial n : ℝ) := by ring

private theorem picard_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E)
    (hmeas : ∀ y : ℝ → E, Continuous y → AEStronglyMeasurable (fun s => f s (y s)))
    (hlip : ∀ R : ℝ, ∃ L : NNReal, ∀ s, |s - t₀| ≤ R → LipschitzWith L (f s))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ s, |s - t₀| ≤ R → ‖f s x₀‖ ≤ M) :
    ∃ x : ℝ → E, Continuous x ∧ ∀ t, x t = x₀ + ∫ s in t₀..t, f s (x s) := by
  have hii := picard_ii f t₀ x₀ hmeas hlip hbd
  let u : ℕ → ℝ → E := fun n =>
    Nat.rec (fun _ => x₀) (fun _ v t => x₀ + ∫ s in t₀..t, f s (v s)) n
  have hu0 : u 0 = fun _ => x₀ := rfl
  have hu : ∀ n t, u (n + 1) t = x₀ + ∫ s in t₀..t, f s (u n s) := fun _ _ => rfl
  have hcont : ∀ n, Continuous (u n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        rw [show u (n + 1) = fun t => x₀ + ∫ s in t₀..t, f s (u n s) from funext (hu n)]
        exact continuous_const.add (intervalIntegral.continuous_primitive (hii (u n) ih) t₀)
  have hstep : ∀ (R : ℝ) (L : NNReal) (M : ℝ), 0 ≤ R →
      (∀ s, |s - t₀| ≤ R → LipschitzWith L (f s)) → (∀ s, |s - t₀| ≤ R → ‖f s x₀‖ ≤ M) →
      ∀ n t, |t - t₀| ≤ R → ‖u (n + 1) t - u n t‖ ≤
        M * (L : ℝ) ^ n * |t - t₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    intro R L M hR hL hM n
    induction n with
    | zero =>
        intro t ht
        rw [hu 0 t, hu0, add_sub_cancel_left]
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs =>
          hM s ((Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hs)).trans ht))
    | succ n hn =>
        intro t ht
        have hM0 : 0 ≤ M := (norm_nonneg (f t₀ x₀)).trans (hM t₀ (by simpa using hR))
        rw [hu (n + 1) t, hu n t, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hii _ (hcont (n + 1)) t₀ t) (hii _ (hcont n) t₀ t)]
        calc
          ‖∫ s in t₀..t, f s (u (n + 1) s) - f s (u n s)‖ ≤
              ∫ s in Set.uIoc t₀ t,
                (M * (L : ℝ) ^ (n + 1)) * |s - t₀| ^ (n + 1) /
                  (Nat.factorial (n + 1) : ℝ) := by
            rw [intervalIntegral.norm_intervalIntegral_eq]
            apply MeasureTheory.norm_integral_le_of_norm_le
            · exact Continuous.integrableOn_uIoc (by fun_prop)
            · apply ae_restrict_mem measurableSet_Ioc |>.mono
              intro s hs
              have hsR := (Set.abs_sub_left_of_mem_uIcc
                (Set.uIoc_subset_uIcc hs)).trans ht
              rw [← dist_eq_norm]
              calc
                dist (f s (u (n + 1) s)) (f s (u n s)) ≤
                    (L : ℝ) * dist (u (n + 1) s) (u n s) :=
                  (hL s hsR).dist_le_mul _ _
                _ ≤ (L : ℝ) *
                      (M * (L : ℝ) ^ n * |s - t₀| ^ (n + 1) /
                        (Nat.factorial (n + 1) : ℝ)) := by
                  gcongr
                  simpa only [dist_eq_norm] using hn s hsR
                _ = (M * (L : ℝ) ^ (n + 1)) * |s - t₀| ^ (n + 1) /
                      (Nat.factorial (n + 1) : ℝ) := by ring
          _ = M * (L : ℝ) ^ (n + 1) * |t - t₀| ^ (n + 2) /
                (Nat.factorial (n + 2) : ℝ) := by
            simpa only [mul_assoc] using picard_integral_majorant t₀ t
              (M * (L : ℝ) ^ (n + 1)) (by positivity) (n + 1)
  set x : ℝ → E := fun t => x₀ + ∑' n, (u (n + 1) t - u n t) with hxdef
  have hconv : ∀ R, 0 ≤ R → TendstoUniformlyOn u x atTop (Metric.closedBall t₀ R) := by
    intro R hR
    obtain ⟨L, hL⟩ := hlip R
    obtain ⟨M, hM⟩ := hbd R
    have hM0 : 0 ≤ M := (norm_nonneg (f t₀ x₀)).trans (hM t₀ (by simpa using hR))
    have hst := hstep R L M hR hL hM
    have hseries : TendstoUniformlyOn
        (fun N t => ∑ n ∈ Finset.range N, (u (n + 1) t - u n t))
        (fun t => ∑' n, (u (n + 1) t - u n t)) atTop (Metric.closedBall t₀ R) := by
      apply tendstoUniformlyOn_tsum_nat (picard_majorant_summable M L R)
      intro n t ht
      have htR : |t - t₀| ≤ R := by
        simpa only [Metric.mem_closedBall, Real.dist_eq] using ht
      exact (hst n t htR).trans
        (picard_estimate_le_majorant M L R (t - t₀) hM0 L.coe_nonneg hR htR n)
    have hadd : TendstoUniformlyOn
        (fun N t => x₀ + ∑ n ∈ Finset.range N, (u (n + 1) t - u n t))
        x atTop (Metric.closedBall t₀ R) := by
      simpa only [Function.comp_def, vadd_eq_add] using
        (uniformContinuous_const_vadd x₀).comp_tendstoUniformlyOn hseries
    apply hadd.congr
    filter_upwards [] with N t ht
    change x₀ + ∑ n ∈ Finset.range N, (u (n + 1) t - u n t) = u N t
    have htel : ∑ n ∈ Finset.range N, (u (n + 1) t - u n t) = u N t - u 0 t :=
      Finset.sum_range_sub (fun n => u n t) N
    rw [htel, congrFun hu0 t]
    abel
  have hxcont : Continuous x := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcontOn := (hconv (|t - t₀| + 1) (by positivity)).continuousOn
      (Filter.Frequently.of_forall fun n => (hcont n).continuousOn)
    apply hcontOn.continuousAt
    apply Metric.closedBall_mem_nhds_of_mem
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  refine ⟨x, hxcont, fun t => ?_⟩
  have hsub : Set.uIcc t₀ t ⊆ Metric.closedBall t₀ |t - t₀| := by
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact Set.abs_sub_left_of_mem_uIcc hs
  have hconvIcc := (hconv |t - t₀| (abs_nonneg _)).mono hsub
  have hint : Tendsto (fun n => ∫ s in t₀..t, f s (u n s)) atTop
      (𝓝 (∫ s in t₀..t, f s (x s))) := by
    obtain ⟨L, hL⟩ := hlip |t - t₀|
    rw [Metric.tendsto_atTop]
    intro ε hε
    set D : ℝ := ((L : ℝ) + 1) * (|t - t₀| + 1) with hD
    have hDpos : 0 < D := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hconvIcc (ε / D) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hii _ (hcont n) t₀ t)
      (hii _ hxcont t₀ t)]
    calc ‖∫ s in t₀..t, f s (u n s) - f s (x s)‖ ≤ ((L : ℝ) * (ε / D)) * |t - t₀| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          have hs' : s ∈ Set.uIcc t₀ t := Set.uIoc_subset_uIcc hs
          have hsR : |s - t₀| ≤ |t - t₀| := Set.abs_sub_left_of_mem_uIcc hs'
          rw [← dist_eq_norm, dist_comm]
          calc dist (f s (x s)) (f s (u n s)) ≤ L * dist (x s) (u n s) :=
                (hL s hsR).dist_le_mul _ _
            _ ≤ L * (ε / D) := by
                gcongr
                exact (hN n hn s hs').le
      _ = ε * ((L : ℝ) * |t - t₀| / D) := by ring
      _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one hDpos, hD]
          nlinarith [abs_nonneg (t - t₀), L.coe_nonneg]
      _ = ε := mul_one ε
  have hleft : Tendsto (fun n => u (n + 1) t) atTop (𝓝 (x t)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 (hconvIcc.tendsto_at (by simp))
  have hright : Tendsto (fun n => u (n + 1) t) atTop (𝓝 (x₀ + ∫ s in t₀..t, f s (x s))) :=
    (tendsto_const_nhds.add hint).congr fun n => (hu n t).symm
  exact tendsto_nhds_unique hleft hright

/-! ### The clamped system -/

private def clamp01 (z : ℝ) : ℝ := max 0 (min z 1)

private theorem clamp01_nonneg (z : ℝ) : 0 ≤ clamp01 z := le_max_left _ _

private theorem clamp01_le_one (z : ℝ) : clamp01 z ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

private theorem abs_clamp01_le (z : ℝ) : |clamp01 z| ≤ 1 := by
  rw [abs_of_nonneg (clamp01_nonneg z)]; exact clamp01_le_one z

private theorem clamp01_eq {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1) : clamp01 z = z := by
  simp [clamp01, min_eq_left h1, max_eq_right h0]

private theorem clamp01_eq_zero {z : ℝ} (h : z ≤ 0) : clamp01 z = 0 := by
  simp [clamp01, min_eq_left (h.trans zero_le_one), max_eq_left h]

private theorem abs_clamp01_sub (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  unfold clamp01
  refine (abs_max_sub_max_le_max 0 (min a 1) 0 (min b 1)).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ?_
  refine (abs_min_sub_min_le_max a 1 b 1).trans ?_
  rw [sub_self, abs_zero]
  exact max_le le_rfl (abs_nonneg _)

private theorem one_le_clamp01_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 1 < a + b) :
    1 ≤ clamp01 a + clamp01 b := by
  rcases le_total a 1 with ha1 | ha1
  · rcases le_total b 1 with hb1 | hb1
    · rw [clamp01_eq ha ha1, clamp01_eq hb hb1]; linarith
    · have : clamp01 b = 1 := by simp [clamp01, min_eq_right hb1]
      linarith [clamp01_nonneg a]
  · have : clamp01 a = 1 := by simp [clamp01, min_eq_right ha1]
    linarith [clamp01_nonneg b]

private def clampedField (p : Params) (v : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (fieldS p v (clamp01 x.1) (clamp01 x.2), fieldR p v (clamp01 x.1) (clamp01 x.2))

private theorem clampedField_lipschitz (p : Params) {U v : ℝ} (hv : |v| ≤ U) :
    LipschitzWith (Real.toNNReal (2 * lipConst p 1 U)) (clampedField p v) := by
  have hU : 0 ≤ U := (abs_nonneg _).trans hv
  have hL := lipConst_nonneg p zero_le_one hU
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (by linarith), Prod.dist_eq, Prod.dist_eq, Real.dist_eq,
    Real.dist_eq, Real.dist_eq, Real.dist_eq]
  have key := field_lipschitz p hv (abs_clamp01_le x.1) (abs_clamp01_le x.2)
    (abs_clamp01_le y.1) (abs_clamp01_le y.2)
  have h1 := abs_clamp01_sub x.1 y.1
  have h2 := abs_clamp01_sub x.2 y.2
  have hm1 := le_max_left |x.1 - y.1| |x.2 - y.2|
  have hm2 := le_max_right |x.1 - y.1| |x.2 - y.2|
  have hbound : lipConst p 1 U * (|clamp01 x.1 - clamp01 y.1| + |clamp01 x.2 - clamp01 y.2|) ≤
      2 * lipConst p 1 U * max |x.1 - y.1| |x.2 - y.2| := by
    nlinarith
  simp only [clampedField]
  apply max_le
  · linarith [abs_nonneg (fieldR p v (clamp01 x.1) (clamp01 x.2) -
      fieldR p v (clamp01 y.1) (clamp01 y.2))]
  · linarith [abs_nonneg (fieldS p v (clamp01 x.1) (clamp01 x.2) -
      fieldS p v (clamp01 y.1) (clamp01 y.2))]

private theorem continuous_clampedField (p : Params) :
    Continuous fun z : ℝ × (ℝ × ℝ) => clampedField p z.1 z.2 := by
  unfold clampedField fieldS fieldR clamp01
  fun_prop

private theorem clamped_hyps (p : Params) {u : ℝ → ℝ} (hu : Measurable u)
    (hU : ∀ T, ∃ U, ∀ t, 0 ≤ t → t ≤ T → |u t| ≤ U) (x₀ : ℝ × ℝ) :
    (∀ y : ℝ → ℝ × ℝ, Continuous y →
      AEStronglyMeasurable (fun s => clampedField p (u |s|) (y s))) ∧
    (∀ R : ℝ, ∃ L : NNReal, ∀ s, |s - 0| ≤ R → LipschitzWith L (clampedField p (u |s|))) ∧
    (∀ R : ℝ, ∃ M : ℝ, ∀ s, |s - 0| ≤ R → ‖clampedField p (u |s|) x₀‖ ≤ M) := by
  refine ⟨fun y hy => ?_, fun R => ?_, fun R => ?_⟩
  · have hu' : Measurable fun s => u |s| := hu.comp continuous_abs.measurable
    exact ((continuous_clampedField p).measurable.comp
      (hu'.prodMk hy.measurable)).aestronglyMeasurable
  · obtain ⟨U, hU'⟩ := hU R
    refine ⟨Real.toNNReal (2 * lipConst p 1 U), fun s hs => clampedField_lipschitz p ?_⟩
    rw [sub_zero] at hs
    exact hU' |s| (abs_nonneg s) hs
  · obtain ⟨U, hU'⟩ := hU R
    refine ⟨2 * lipConst p 1 U * ‖x₀‖, fun s hs => ?_⟩
    rw [sub_zero] at hs
    have hv := hU' |s| (abs_nonneg s) hs
    have hlip := clampedField_lipschitz p hv
    have hL := lipConst_nonneg p zero_le_one ((abs_nonneg _).trans hv)
    have h0 : clampedField p (u |s|) 0 = 0 := by
      simp [clampedField, fieldS, fieldR, clamp01]
    calc ‖clampedField p (u |s|) x₀‖
        = dist (clampedField p (u |s|) x₀) (clampedField p (u |s|) 0) := by
          rw [h0, dist_zero_right]
      _ ≤ (Real.toNNReal (2 * lipConst p 1 U) : ℝ) * dist x₀ 0 := hlip.dist_le_mul _ _
      _ = 2 * lipConst p 1 U * ‖x₀‖ := by
          rw [Real.coe_toNNReal _ (by linarith), dist_zero_right]

private theorem nonpos_of_last_time {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) (h0 : φ 0 ≤ 0)
    (hstep : ∀ a b, 0 ≤ a → a < b → (∀ t ∈ Ioc a b, 0 < φ t) → φ b ≤ φ a) :
    ∀ t, 0 ≤ t → φ t ≤ 0 := by
  intro t1 ht1
  by_contra hpos
  rw [not_le] at hpos
  set A : Set ℝ := Icc 0 t1 ∩ φ ⁻¹' Iic 0 with hA
  have hAc : IsClosed A :=
    (hφ.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA0 : (0 : ℝ) ∈ A := ⟨⟨le_rfl, ht1⟩, h0⟩
  have hAbdd : BddAbove A := ⟨t1, fun t ht => ht.1.2⟩
  have haA : sSup A ∈ A := hAc.csSup_mem ⟨0, hA0⟩ hAbdd
  have ha0 : 0 ≤ sSup A := haA.1.1
  have hat1 : sSup A < t1 := by
    refine lt_of_le_of_ne haA.1.2 fun h => ?_
    have := haA.2
    rw [h] at this
    exact absurd (this : φ t1 ≤ 0) (not_le.mpr hpos)
  have hpos' : ∀ t ∈ Ioc (sSup A) t1, 0 < φ t := by
    intro t ht
    by_contra hle
    have htA : t ∈ A := ⟨⟨ha0.trans ht.1.le, ht.2⟩, not_lt.mp hle⟩
    exact absurd (le_csSup hAbdd htA) (not_le.mpr ht.1)
  have := hstep _ t1 ha0 hat1 hpos'
  have := haA.2
  simp only [mem_preimage, mem_Iic] at this
  linarith

private theorem integral_clm_diff {F : ℝ → ℝ × ℝ} {x : ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ}
    (hx : ∀ t, x t = x₀ + ∫ s in (0 : ℝ)..t, F s)
    (hii : ∀ a b, IntervalIntegrable F volume a b) (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (a b : ℝ) :
    ℓ (x b) - ℓ (x a) = ∫ s in a..b, ℓ (F s) := by
  rw [← map_sub, hx b, hx a, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hii 0 b) (hii 0 a),
    ℓ.intervalIntegral_comp_comm (hii a b)]

private theorem exists_solution_mem (p : Params) (hε : 0 ≤ p.ε) (hα : 0 ≤ p.α) (hd : 0 ≤ p.d)
    (hpr : 0 ≤ p.pr) {u : ℝ → ℝ} (hu : Measurable u) (hu0 : ∀ t, 0 ≤ t → 0 ≤ u t)
    (hU : ∀ T, ∃ U, ∀ t, 0 ≤ t → t ≤ T → |u t| ≤ U) {S₀ R₀ : ℝ}
    (h₀ : (S₀, R₀) ∈ triangle) :
    ∃ S R : ℝ → ℝ, IsSolution p u S₀ R₀ S R ∧ ∀ t, 0 ≤ t → (S t, R t) ∈ triangle := by
  obtain ⟨hmeas, hlip, hbd⟩ := clamped_hyps p hu hU (S₀, R₀)
  obtain ⟨x, hxc, hx⟩ := picard_exists (fun s => clampedField p (u |s|)) 0 (S₀, R₀)
    hmeas hlip hbd
  have hii : ∀ a b, IntervalIntegrable (fun s => clampedField p (u |s|) (x s)) volume a b :=
    picard_ii _ 0 _ hmeas hlip hbd x hxc
  have hdiff := integral_clm_diff hx hii
  have hx0 : x 0 = (S₀, R₀) := by simpa using hx 0
  obtain ⟨hS₀, hR₀, hV₀⟩ := h₀
  have hfst : ∀ z : ℝ × ℝ, ContinuousLinearMap.fst ℝ ℝ ℝ z = z.1 := fun _ => rfl
  have hsnd : ∀ z : ℝ × ℝ, ContinuousLinearMap.snd ℝ ℝ ℝ z = z.2 := fun _ => rfl
  have hsum : ∀ z : ℝ × ℝ,
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) z = z.1 + z.2 :=
    fun _ => rfl
  have hdS := hdiff (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have hdR := hdiff (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdV := hdiff (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  simp only [hfst, hsnd, hsum, clampedField] at hdS hdR hdV
  have hSc : Continuous fun t => (x t).1 := hxc.fst
  have hRc : Continuous fun t => (x t).2 := hxc.snd
  -- nonnegativity of the sensitive component
  have hSnn : ∀ t, 0 ≤ t → 0 ≤ (x t).1 := by
    have := nonpos_of_last_time (φ := fun t => -(x t).1) hSc.neg.continuousOn
      (by simp [hx0, hS₀]) (fun a b _ hab hpos => by
        have h := hdS a b
        have hz : ∫ s in a..b, fieldS p (u |s|) (clamp01 (x s).1) (clamp01 (x s).2) = 0 := by
          rw [intervalIntegral.integral_of_le hab.le]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          rw [clamp01_eq_zero (z := (x s).1) (by linarith [hpos s hs])]
          simp [fieldS]
        change -(x b).1 ≤ -(x a).1
        linarith)
    exact fun t ht => by linarith [this t ht]
  have hRnn : ∀ t, 0 ≤ t → 0 ≤ (x t).2 := by
    have := nonpos_of_last_time (φ := fun t => -(x t).2) hRc.neg.continuousOn
      (by simp [hx0, hR₀]) (fun a b ha hab hpos => by
        have h := hdR a b
        have hz : 0 ≤ ∫ s in a..b, fieldR p (u |s|) (clamp01 (x s).1) (clamp01 (x s).2) := by
          rw [intervalIntegral.integral_of_le hab.le]
          refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
          rw [clamp01_eq_zero (z := (x s).2) (by linarith [hpos s hs])]
          have hv := hu0 |s| (abs_nonneg s)
          have hc := clamp01_nonneg (x s).1
          simp only [fieldR, mul_zero, zero_add]
          exact mul_nonneg (add_nonneg hε (mul_nonneg hα hv)) hc
        change -(x b).2 ≤ -(x a).2
        linarith)
    exact fun t ht => by linarith [this t ht]
  have hVle : ∀ t, 0 ≤ t → (x t).1 + (x t).2 ≤ 1 := by
    have := nonpos_of_last_time (φ := fun t => (x t).1 + (x t).2 - 1)
      (hSc.add hRc |>.sub continuous_const).continuousOn
      (by simp [hx0]; linarith) (fun a b ha hab hpos => by
        have h := hdV a b
        have hz : ∫ s in a..b, (fieldS p (u |s|) (clamp01 (x s).1) (clamp01 (x s).2) +
            fieldR p (u |s|) (clamp01 (x s).1) (clamp01 (x s).2)) ≤ 0 := by
          rw [intervalIntegral.integral_of_le hab.le]
          refine setIntegral_nonpos measurableSet_Ioc fun s hs => ?_
          have hs0 : 0 ≤ s := ha.trans hs.1.le
          have h1 := one_le_clamp01_add (hSnn s hs0) (hRnn s hs0)
            (by linarith [hpos s hs])
          have hv := hu0 |s| (abs_nonneg s)
          have hc1 := clamp01_nonneg (x s).1
          have hc2 := clamp01_nonneg (x s).2
          have hexp : ∀ v a b' : ℝ, fieldS p v a b' + fieldR p v a b' =
              (1 - (a + b')) * (a + p.pr * b') - p.d * v * a := by
            intro v a b'; unfold fieldS fieldR; ring
          rw [hexp]
          have : 0 ≤ (clamp01 (x s).1 + p.pr * clamp01 (x s).2) :=
            add_nonneg hc1 (mul_nonneg hpr hc2)
          have : 0 ≤ p.d * u |s| * clamp01 (x s).1 := mul_nonneg (mul_nonneg hd hv) hc1
          nlinarith
        change (x b).1 + (x b).2 - 1 ≤ (x a).1 + (x a).2 - 1
        linarith)
    exact fun t ht => by linarith [this t ht]
  refine ⟨fun t => (x t).1, fun t => (x t).2, ⟨hSc.continuousOn, hRc.continuousOn, ?_⟩,
    fun t ht => ⟨hSnn t ht, hRnn t ht, hVle t ht⟩⟩
  intro t ht
  have hcongr : ∀ s ∈ uIcc 0 t, u |s| = u s ∧ clamp01 (x s).1 = (x s).1 ∧
      clamp01 (x s).2 = (x s).2 := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have h1 := hVle s hs.1
    have h2 := hSnn s hs.1
    have h3 := hRnn s hs.1
    refine ⟨by rw [abs_of_nonneg hs.1], clamp01_eq h2 (by linarith), clamp01_eq h3 ?_⟩
    linarith
  constructor
  · have h := hdS 0 t
    rw [hx0] at h
    have hc : ∫ s in (0 : ℝ)..t, fieldS p (u |s|) (clamp01 (x s).1) (clamp01 (x s).2) =
        ∫ s in (0 : ℝ)..t, fieldS p (u s) (x s).1 (x s).2 :=
      intervalIntegral.integral_congr fun s hs => by
        simp only [(hcongr s hs).1, (hcongr s hs).2.1, (hcongr s hs).2.2]
    rw [hc] at h
    change (x t).1 = S₀ + ∫ s in (0 : ℝ)..t, fieldS p (u s) (x s).1 (x s).2
    simp only at h
    linarith
  · have h := hdR 0 t
    rw [hx0] at h
    have hc : ∫ s in (0 : ℝ)..t, fieldR p (u |s|) (clamp01 (x s).1) (clamp01 (x s).2) =
        ∫ s in (0 : ℝ)..t, fieldR p (u s) (x s).1 (x s).2 :=
      intervalIntegral.integral_congr fun s hs => by
        simp only [(hcongr s hs).1, (hcongr s hs).2.1, (hcongr s hs).2.2]
    rw [hc] at h
    change (x t).2 = R₀ + ∫ s in (0 : ℝ)..t, fieldR p (u s) (x s).1 (x s).2
    simp only at h
    linarith

/-! ### Uniqueness -/

private theorem integrand_ii {u S R : ℝ → ℝ} (hu : Measurable u)
    (hU : ∀ T, ∃ U, ∀ t, 0 ≤ t → t ≤ T → |u t| ≤ U)
    (hS : ContinuousOn S (Ici 0)) (hR : ContinuousOn R (Ici 0)) (g : ℝ → ℝ → ℝ → ℝ)
    (hg : Continuous fun z : ℝ × ℝ × ℝ => g z.1 z.2.1 z.2.2) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : IntervalIntegrable (fun s => g (u s) (S s) (R s)) volume a b := by
  have hsub : uIcc a b ⊆ Ici 0 := fun s hs => le_trans (le_min ha hb) hs.1
  obtain ⟨U, hU'⟩ := hU (max a b)
  obtain ⟨K1, hK1⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (hS.mono hsub)
  obtain ⟨K2, hK2⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    (hR.mono hsub)
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -U) (b := U)).prod
    ((isCompact_Icc (a := -K1) (b := K1)).prod
      (isCompact_Icc (a := -K2) (b := K2)))).exists_bound_of_continuousOn hg.continuousOn
  refine IntegrableOn.intervalIntegrable ⟨?_, HasFiniteIntegral.restrict_of_bounded (C := M)
    isCompact_uIcc.measure_lt_top ?_⟩
  · have h1 : AEMeasurable (fun s => (u s, S s, R s)) (volume.restrict (uIcc a b)) :=
      hu.aemeasurable.prodMk
        (((hS.mono hsub).aestronglyMeasurable measurableSet_uIcc).aemeasurable.prodMk
          ((hR.mono hsub).aestronglyMeasurable measurableSet_uIcc).aemeasurable)
    exact (hg.measurable.comp_aemeasurable h1).aestronglyMeasurable
  · refine (ae_restrict_mem measurableSet_uIcc).mono fun s hs => ?_
    have hs0 : 0 ≤ s := hsub hs
    have h1 := abs_le.mp (hU' s hs0 hs.2)
    have h2 := hK1 s hs
    have h3 := hK2 s hs
    rw [Real.norm_eq_abs, abs_le] at h2 h3
    exact hM (u s, S s, R s) ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩, ⟨h3.1, h3.2⟩⟩

private theorem solution_unique (p : Params) {u : ℝ → ℝ} (hu : Measurable u)
    (hU : ∀ T, ∃ U, ∀ t, 0 ≤ t → t ≤ T → |u t| ≤ U) {S₀ R₀ : ℝ} {S R S' R' : ℝ → ℝ}
    (h : IsSolution p u S₀ R₀ S R) (h' : IsSolution p u S₀ R₀ S' R') :
    ∀ t, 0 ≤ t → S t = S' t ∧ R t = R' t := by
  intro T hT
  obtain ⟨hSc, hRc, hI⟩ := h
  obtain ⟨hSc', hRc', hI'⟩ := h'
  obtain ⟨U, hU'⟩ := hU T
  have hsub : Icc 0 T ⊆ Ici 0 := Icc_subset_Ici_self
  obtain ⟨K1, hK1⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hSc.mono hsub)
  obtain ⟨K2, hK2⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hRc.mono hsub)
  obtain ⟨K3, hK3⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hSc'.mono hsub)
  obtain ⟨K4, hK4⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
    (hRc'.mono hsub)
  set K := max (max K1 K2) (max K3 K4)
  have hb : ∀ s ∈ Icc 0 T, |S s| ≤ K ∧ |R s| ≤ K ∧ |S' s| ≤ K ∧ |R' s| ≤ K := by
    intro s hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (hK1 s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hK2 s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hK3 s hs).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hK4 s hs).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hU0 : 0 ≤ U := (abs_nonneg _).trans (hU' 0 le_rfl hT)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hb 0 ⟨le_rfl, hT⟩).1
  set L := lipConst p K U
  have hL0 : 0 ≤ L := lipConst_nonneg p hK0 hU0
  set w : ℝ → ℝ := fun s => |S s - S' s| + |R s - R' s| with hw
  have hwc : ContinuousOn w (Icc 0 T) :=
    (((hSc.mono hsub).sub (hSc'.mono hsub)).abs).add (((hRc.mono hsub).sub (hRc'.mono hsub)).abs)
  have hgS := fun a b (ha : (0 : ℝ) ≤ a) (hb : 0 ≤ b) => integrand_ii hu hU hSc hRc (fieldS p)
    (by unfold fieldS; fun_prop) ha hb
  have hgR := fun a b (ha : (0 : ℝ) ≤ a) (hb : 0 ≤ b) => integrand_ii hu hU hSc hRc (fieldR p)
    (by unfold fieldR; fun_prop) ha hb
  have hgS' := fun a b (ha : (0 : ℝ) ≤ a) (hb : 0 ≤ b) => integrand_ii hu hU hSc' hRc' (fieldS p)
    (by unfold fieldS; fun_prop) ha hb
  have hgR' := fun a b (ha : (0 : ℝ) ≤ a) (hb : 0 ≤ b) => integrand_ii hu hU hSc' hRc' (fieldR p)
    (by unfold fieldR; fun_prop) ha hb
  have hbound : ∀ t ∈ Icc 0 T, w t ≤ 0 + L * ∫ s in (0 : ℝ)..t, w s := by
    intro t ht
    have hS : S t - S' t = ∫ s in (0 : ℝ)..t,
        (fieldS p (u s) (S s) (R s) - fieldS p (u s) (S' s) (R' s)) := by
      rw [intervalIntegral.integral_sub (hgS 0 t le_rfl ht.1) (hgS' 0 t le_rfl ht.1),
        (hI t ht.1).1, (hI' t ht.1).1]
      ring
    have hR : R t - R' t = ∫ s in (0 : ℝ)..t,
        (fieldR p (u s) (S s) (R s) - fieldR p (u s) (S' s) (R' s)) := by
      rw [intervalIntegral.integral_sub (hgR 0 t le_rfl ht.1) (hgR' 0 t le_rfl ht.1),
        (hI t ht.1).2, (hI' t ht.1).2]
      ring
    have hiS := ((hgS 0 t le_rfl ht.1).sub (hgS' 0 t le_rfl ht.1)).abs
    have hiR := ((hgR 0 t le_rfl ht.1).sub (hgR' 0 t le_rfl ht.1)).abs
    have hwi : IntervalIntegrable w volume 0 t :=
      (hwc.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)).intervalIntegrable
    calc w t = |S t - S' t| + |R t - R' t| := rfl
      _ ≤ (∫ s in (0 : ℝ)..t, |fieldS p (u s) (S s) (R s) - fieldS p (u s) (S' s) (R' s)|) +
          ∫ s in (0 : ℝ)..t, |fieldR p (u s) (S s) (R s) - fieldR p (u s) (S' s) (R' s)| := by
          rw [hS, hR]
          exact add_le_add (intervalIntegral.abs_integral_le_integral_abs ht.1)
            (intervalIntegral.abs_integral_le_integral_abs ht.1)
      _ = ∫ s in (0 : ℝ)..t,
            (|fieldS p (u s) (S s) (R s) - fieldS p (u s) (S' s) (R' s)| +
              |fieldR p (u s) (S s) (R s) - fieldR p (u s) (S' s) (R' s)|) :=
          (intervalIntegral.integral_add hiS hiR).symm
      _ ≤ ∫ s in (0 : ℝ)..t, L * w s := by
          refine intervalIntegral.integral_mono_on ht.1 (hiS.add hiR) (hwi.const_mul L) ?_
          intro s hs
          have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          obtain ⟨b1, b2, b3, b4⟩ := hb s hs'
          exact field_lipschitz p (hU' s hs.1 (hs.2.trans ht.2)) b1 b2 b3 b4
      _ = 0 + L * ∫ s in (0 : ℝ)..t, w s := by
          rw [intervalIntegral.integral_const_mul, zero_add]
  have hg := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral hL0 hwc.integrableOn_Icc
    (fun t _ => by positivity) hbound T ⟨hT, le_rfl⟩
  rw [zero_mul] at hg
  have h1 : |S T - S' T| = 0 := le_antisymm (by linarith [abs_nonneg (R T - R' T)])
    (abs_nonneg _)
  have h2 : |R T - R' T| = 0 := le_antisymm (by linarith [abs_nonneg (S T - S' T)])
    (abs_nonneg _)
  exact ⟨sub_eq_zero.mp (abs_eq_zero.mp h1), sub_eq_zero.mp (abs_eq_zero.mp h2)⟩

/-! ### Well-posedness, invariance and eventual resistance -/

private theorem dose_bounds {umax : ℝ} {u : ℝ → ℝ} (hu : IsDose umax u) :
    ∀ T, ∃ U, ∀ t, 0 ≤ t → t ≤ T → |u t| ≤ U :=
  fun _ => ⟨umax, fun t ht _ => by rw [abs_of_nonneg (hu.2 t ht).1]; exact (hu.2 t ht).2⟩

/-- **Well-posedness and invariance of the triangle.** Let `p` be admissible (`ε > 0`,
`α ≥ 0`, `d ≥ 0` and `p_r > 0`), let `u` satisfy `IsDose umax u`, and let `(S₀, R₀)` lie in the
triangle `T`. Then the system has a solution from `(S₀, R₀)` on `[0, ∞)`, any two such solutions
agree at every `t ≥ 0`, and every such solution satisfies `(S(t), R(t)) ∈ T` for every `t ≥ 0`.

Proof: Picard iteration for the system with both coordinates clamped to `[0, 1]`, a last-exit
argument showing that its solution stays in `T`, and Gronwall's inequality in integral form for
uniqueness.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Appendix, Theorem 1. -/
theorem exists_unique_solution {p : Params} (hp : p.Admissible) {umax : ℝ} {u : ℝ → ℝ}
    (hu : IsDose umax u) {S₀ R₀ : ℝ} (h₀ : (S₀, R₀) ∈ triangle) :
    (∃ S R : ℝ → ℝ, IsSolution p u S₀ R₀ S R) ∧
      (∀ S R S' R' : ℝ → ℝ, IsSolution p u S₀ R₀ S R → IsSolution p u S₀ R₀ S' R' →
        ∀ t, 0 ≤ t → S t = S' t ∧ R t = R' t) ∧
      ∀ S R : ℝ → ℝ, IsSolution p u S₀ R₀ S R → ∀ t, 0 ≤ t → (S t, R t) ∈ triangle := by
  obtain ⟨hε, hα, hd, hpr⟩ := hp
  obtain ⟨S, R, hsol, hmem⟩ := exists_solution_mem p hε.le hα hd hpr.le hu.1
    (fun t ht => (hu.2 t ht).1) (dose_bounds hu) h₀
  refine ⟨⟨S, R, hsol⟩, fun S₁ R₁ S₂ R₂ h₁ h₂ => solution_unique p hu.1 (dose_bounds hu) h₁ h₂,
    fun S' R' h' t ht => ?_⟩
  obtain ⟨e1, e2⟩ := solution_unique p hu.1 (dose_bounds hu) h' hsol t ht
  rw [e1, e2]
  exact hmem t ht

/-- **The tumour-free state is an equilibrium.** For all parameters `p` and every control
`u : ℝ → ℝ`, the zero functions solve the system from `(0, 0)`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Appendix, proof of Theorem 1. -/
theorem isSolution_zero (p : Params) (u : ℝ → ℝ) :
    IsSolution p u 0 0 (fun _ => 0) (fun _ => 0) := by
  refine ⟨continuousOn_const, continuousOn_const, fun t _ => ?_⟩
  simp [fieldS, fieldR]

/-- **The fully resistant state is an equilibrium.** For all parameters `p` and every
control `u : ℝ → ℝ`, the constant functions `S = 0` and `R = 1` solve the system from `(0, 1)`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Appendix, proof of Theorem 1. -/
theorem isSolution_resistant (p : Params) (u : ℝ → ℝ) :
    IsSolution p u 0 1 (fun _ => 0) (fun _ => 1) := by
  refine ⟨continuousOn_const, continuousOn_const, fun t _ => ?_⟩
  simp [fieldS, fieldR]

/-- **Eventual resistance under every dose.** Let `p` be admissible (`ε > 0`, `α ≥ 0`,
`d ≥ 0` and `p_r > 0`), let `u` satisfy `IsDose umax u`, let `(S₀, R₀)` lie in the triangle `T`
with `(S₀, R₀) ≠ (0, 0)`, and let `(S, R)` be a solution from `(S₀, R₀)`. Then
`(S(t), R(t)) → (0, 1)` as `t → ∞`.

Proof: `R` is nondecreasing and bounded, `ε ∫₀^∞ S ≤ 1` and `Ṡ ≤ 1` force `S(t) → 0`, and a
limit of `R` less than `1` would make `R` grow without bound once it is positive.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Appendix, Theorem 2. -/
theorem tendsto_resistant {p : Params} (hp : p.Admissible) {umax : ℝ} {u : ℝ → ℝ}
    (hu : IsDose umax u) {S₀ R₀ : ℝ} (h₀ : (S₀, R₀) ∈ triangle) (hne : (S₀, R₀) ≠ (0, 0))
    {S R : ℝ → ℝ} (hsol : IsSolution p u S₀ R₀ S R) :
    Tendsto (fun t => (S t, R t)) atTop (𝓝 (0, 1)) := by
  have hT := (exists_unique_solution hp hu h₀).2.2 S R hsol
  obtain ⟨hε, hα, hd, hpr⟩ := hp
  have hU := dose_bounds hu
  obtain ⟨hSc, hRc, hI⟩ := hsol
  have hiS : ∀ a b, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun s => fieldS p (u s) (S s) (R s)) volume a b :=
    fun a b ha hb => integrand_ii hu.1 hU hSc hRc (fieldS p) (by unfold fieldS; fun_prop) ha hb
  have hiR : ∀ a b, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun s => fieldR p (u s) (S s) (R s)) volume a b :=
    fun a b ha hb => integrand_ii hu.1 hU hSc hRc (fieldR p) (by unfold fieldR; fun_prop) ha hb
  have hdS : ∀ a b, 0 ≤ a → 0 ≤ b → S b - S a = ∫ s in a..b, fieldS p (u s) (S s) (R s) := by
    intro a b ha hb
    rw [(hI b hb).1, (hI a ha).1, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hiS 0 b le_rfl hb) (hiS 0 a le_rfl ha)]
  have hdR : ∀ a b, 0 ≤ a → 0 ≤ b → R b - R a = ∫ s in a..b, fieldR p (u s) (S s) (R s) := by
    intro a b ha hb
    rw [(hI b hb).2, (hI a ha).2, add_sub_add_left_eq_sub,
      intervalIntegral.integral_interval_sub_left (hiR 0 b le_rfl hb) (hiR 0 a le_rfl ha)]
  have hS0 : S 0 = S₀ := by simpa using (hI 0 le_rfl).1
  have hR0 : R 0 = R₀ := by simpa using (hI 0 le_rfl).2
  have hgR : ∀ s, 0 ≤ s → p.ε * S s ≤ fieldR p (u s) (S s) (R s) := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hT s hs
    have hu' := (hu.2 s hs).1
    have e1 : 0 ≤ p.pr * (1 - (S s + R s)) * R s :=
      mul_nonneg (mul_nonneg hpr.le (by linarith)) h2
    have e2 : 0 ≤ p.α * u s * S s := mul_nonneg (mul_nonneg hα hu') h1
    have e3 : fieldR p (u s) (S s) (R s) =
        p.pr * (1 - (S s + R s)) * R s + p.ε * S s + p.α * u s * S s := by
      unfold fieldR; ring
    linarith
  have hgS : ∀ s, 0 ≤ s → fieldS p (u s) (S s) (R s) ≤ 1 := by
    intro s hs
    obtain ⟨h1, h2, h3⟩ := hT s hs
    have hu' := (hu.2 s hs).1
    have e1 : 0 ≤ (S s + R s) * S s := mul_nonneg (add_nonneg h1 h2) h1
    have e2 : 0 ≤ p.α * u s * S s := mul_nonneg (mul_nonneg hα hu') h1
    have e3 : 0 ≤ p.d * u s * S s := mul_nonneg (mul_nonneg hd hu') h1
    have e4 : 0 ≤ p.ε * S s := mul_nonneg hε.le h1
    have e5 : fieldS p (u s) (S s) (R s) =
        S s - (S s + R s) * S s - p.ε * S s - p.α * u s * S s - p.d * u s * S s := by
      unfold fieldS; ring
    linarith
  have hRmono : ∀ a b, 0 ≤ a → a ≤ b → R a ≤ R b := by
    intro a b ha hab
    have h1 := hdR a b ha (ha.trans hab)
    have h2 : 0 ≤ ∫ s in a..b, fieldR p (u s) (S s) (R s) :=
      intervalIntegral.integral_nonneg hab fun s hs =>
        (mul_nonneg hε.le (hT s (ha.trans hs.1)).1).trans (hgR s (ha.trans hs.1))
    linarith
  -- the resistant fraction converges
  set Rt : ℝ → ℝ := fun t => R (max t 0) with hRt
  have hRt_mono : Monotone Rt := fun a b hab =>
    hRmono _ _ (le_max_right a 0) (max_le_max hab le_rfl)
  have hRt_bdd : BddAbove (range Rt) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := hT (max t 0) (le_max_right t 0)
    simp only [hRt]
    linarith [this.1, this.2.2]
  set Rs := ⨆ t, Rt t with hRs
  have hRlim : Tendsto R atTop (𝓝 Rs) := by
    refine Tendsto.congr' ?_ (tendsto_atTop_ciSup hRt_mono hRt_bdd)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [hRt, max_eq_left ht]
  have hRs_le : Rs ≤ 1 := by
    refine ciSup_le fun t => ?_
    have := hT (max t 0) (le_max_right t 0)
    simp only [hRt]
    linarith [this.1, this.2.2]
  -- the sensitive fraction is integrable on `[0, ∞)`
  have hSi : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable S volume a b := fun a b ha hb =>
    (hSc.mono fun s (hs : s ∈ uIcc a b) => le_trans (le_min ha hb) hs.1).intervalIntegrable
  set G : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, S s with hG
  have hGle : ∀ t, 0 ≤ t → p.ε * G t ≤ 1 := by
    intro t ht
    have h1 : p.ε * G t = ∫ s in (0 : ℝ)..t, p.ε * S s :=
      (intervalIntegral.integral_const_mul _ _).symm
    have h2 : ∫ s in (0 : ℝ)..t, p.ε * S s ≤ ∫ s in (0 : ℝ)..t, fieldR p (u s) (S s) (R s) :=
      intervalIntegral.integral_mono_on ht ((hSi 0 t le_rfl ht).const_mul _)
        (hiR 0 t le_rfl ht) fun s hs => hgR s hs.1
    have h3 := hdR 0 t le_rfl ht
    have h4 := hT t ht
    have h5 := hT 0 le_rfl
    linarith [h4.1, h4.2.2, h5.2.1]
  have hGmono : ∀ a b, 0 ≤ a → a ≤ b → G a ≤ G b := by
    intro a b ha hab
    have h1 : G b - G a = ∫ s in a..b, S s :=
      intervalIntegral.integral_interval_sub_left (hSi 0 b le_rfl (ha.trans hab))
        (hSi 0 a le_rfl ha)
    have h2 : 0 ≤ ∫ s in a..b, S s :=
      intervalIntegral.integral_nonneg hab fun s hs => (hT s (ha.trans hs.1)).1
    linarith
  set Gt : ℝ → ℝ := fun t => G (max t 0) with hGt
  have hGt_mono : Monotone Gt := fun a b hab =>
    hGmono _ _ (le_max_right a 0) (max_le_max hab le_rfl)
  have hGt_bdd : BddAbove (range Gt) := by
    refine ⟨1 / p.ε, ?_⟩
    rintro _ ⟨t, rfl⟩
    change G (max t 0) ≤ 1 / p.ε
    rw [le_div_iff₀ hε]
    linarith [hGle (max t 0) (le_max_right t 0)]
  have hGlim : Tendsto G atTop (𝓝 (⨆ t, Gt t)) := by
    refine Tendsto.congr' ?_ (tendsto_atTop_ciSup hGt_mono hGt_bdd)
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp [hGt, max_eq_left ht]
  have hGdiff : ∀ h : ℝ, Tendsto (fun t => G t - G (t - h)) atTop (𝓝 0) := by
    intro h
    have hshift : Tendsto (fun t : ℝ => t - h) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-h) tendsto_id).congr fun t => by
        simp [sub_eq_add_neg]
    simpa using hGlim.sub (hGlim.comp hshift)
  -- the sensitive fraction tends to zero
  have hSlim : Tendsto S atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => ?_, fun δ hδ => ?_⟩
    · filter_upwards [eventually_ge_atTop 0] with t ht using ha.trans_le (hT t ht).1
    · set η : ℝ := min δ 1 with hηdef
      have hη0 : 0 < η := lt_min hδ one_pos
      have hηδ : η ≤ δ := min_le_left _ _
      set h : ℝ := η / 2 with hhdef
      have hh0 : 0 < h := by positivity
      have hev := (hGdiff h).eventually (gt_mem_nhds (show (0 : ℝ) < h * (η / 2) by positivity))
      filter_upwards [hev, eventually_ge_atTop h] with t ht1 ht2
      by_contra hcon
      rw [not_lt] at hcon
      have ht0 : 0 ≤ t := hh0.le.trans ht2
      have hth : 0 ≤ t - h := by linarith
      have hlow : ∀ s ∈ Icc (t - h) t, η / 2 ≤ S s := by
        intro s hs
        have hs0 : 0 ≤ s := hth.trans hs.1
        have e1 := hdS s t hs0 ht0
        have e2 : ∫ r in s..t, fieldS p (u r) (S r) (R r) ≤ ∫ _ in s..t, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs.2 (hiS s t hs0 ht0) intervalIntegrable_const
            fun r hr => hgS r (hs0.trans hr.1)
        have e3 : ∫ _ in s..t, (1 : ℝ) = t - s := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith [hs.1]
      have hint : h * (η / 2) ≤ ∫ s in (t - h)..t, S s := by
        have e1 : ∫ _ in (t - h)..t, (η / 2) ≤ ∫ s in (t - h)..t, S s :=
          intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
            (hSi _ _ hth ht0) hlow
        have e2 : ∫ _ in (t - h)..t, (η / 2) = h * (η / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        linarith
      have hsplit : G t - G (t - h) = ∫ s in (t - h)..t, S s :=
        intervalIntegral.integral_interval_sub_left (hSi 0 t le_rfl ht0)
          (hSi 0 (t - h) le_rfl hth)
      linarith
  -- the resistant fraction becomes positive
  have hpos : ∃ t1, 0 ≤ t1 ∧ 0 < R t1 := by
    rcases lt_or_eq_of_le (hT 0 le_rfl).2.1 with h | h
    · exact ⟨0, le_rfl, h⟩
    · have hS0pos : 0 < S 0 := by
        rcases lt_or_eq_of_le (hT 0 le_rfl).1 with h' | h'
        · exact h'
        · exfalso
          apply hne
          have e1 : S₀ = 0 := by rw [← hS0]; exact h'.symm
          have e2 : R₀ = 0 := by rw [← hR0]; exact h.symm
          rw [e1, e2]
      obtain ⟨δ, hδ, hδS⟩ := Metric.continuousWithinAt_iff.1 (hSc 0 (mem_Ici.2 le_rfl))
        (S 0 / 2) (by positivity)
      refine ⟨δ / 2, by positivity, ?_⟩
      have e1 := hdR 0 (δ / 2) le_rfl (by positivity)
      have e2 : ∫ _ in (0 : ℝ)..(δ / 2), p.ε * (S 0 / 2) ≤
          ∫ s in (0 : ℝ)..(δ / 2), fieldR p (u s) (S s) (R s) := by
        refine intervalIntegral.integral_mono_on (by positivity) intervalIntegrable_const
          (hiR _ _ le_rfl (by positivity)) fun s hs => ?_
        have hd' : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
          linarith [hs.2]
        have h1 := hδS hs.1 hd'
        rw [Real.dist_eq, abs_lt] at h1
        have h2 := mul_le_mul_of_nonneg_left (by linarith : S 0 / 2 ≤ S s) hε.le
        linarith [hgR s hs.1]
      have e3 : ∫ _ in (0 : ℝ)..(δ / 2), p.ε * (S 0 / 2) = δ / 2 * (p.ε * (S 0 / 2)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      have : 0 < δ / 2 * (p.ε * (S 0 / 2)) := by positivity
      linarith
  -- the limit of the resistant fraction is one
  have hVlim : Tendsto (fun t => S t + R t) atTop (𝓝 Rs) := by
    simpa using hSlim.add hRlim
  have hRs1 : Rs = 1 := by
    by_contra hne1
    have hlt : Rs < 1 := lt_of_le_of_ne hRs_le hne1
    set η : ℝ := (1 - Rs) / 2 with hηdef
    have hη : 0 < η := by linarith
    obtain ⟨t1, ht1, hRt1⟩ := hpos
    obtain ⟨T0, hT0⟩ := eventually_atTop.1 ((tendsto_order.1 hVlim).2 (Rs + η) (by linarith))
    set T1 := max T0 t1 with hT1def
    have hT1 : 0 ≤ T1 := ht1.trans (le_max_right _ _)
    have hRT1 : 0 < R T1 := hRt1.trans_le (hRmono _ _ ht1 (le_max_right _ _))
    set c : ℝ := p.pr * η * R T1 with hcdef
    have hc : 0 < c := by positivity
    set t2 : ℝ := T1 + 2 / c with ht2def
    have ht2 : T1 ≤ t2 := by
      have : 0 < 2 / c := by positivity
      linarith
    have e1 := hdR T1 t2 hT1 (hT1.trans ht2)
    have e2 : ∫ _ in T1..t2, c ≤ ∫ s in T1..t2, fieldR p (u s) (S s) (R s) := by
      refine intervalIntegral.integral_mono_on ht2 intervalIntegrable_const
        (hiR _ _ hT1 (hT1.trans ht2)) fun s hs => ?_
      have hs0 : 0 ≤ s := hT1.trans hs.1
      obtain ⟨h1, h2, h3⟩ := hT s hs0
      have hV : S s + R s < Rs + η := hT0 s ((le_max_left _ _).trans hs.1)
      have hRs' : R T1 ≤ R s := hRmono _ _ hT1 hs.1
      have hfR : fieldR p (u s) (S s) (R s) =
          p.pr * (1 - (S s + R s)) * R s + p.ε * S s + p.α * u s * S s := by
        unfold fieldR; ring
      have hu' := (hu.2 s hs0).1
      have hη' : η ≤ 1 - (S s + R s) := by linarith
      have hm : c ≤ p.pr * (1 - (S s + R s)) * R s :=
        mul_le_mul (mul_le_mul_of_nonneg_left hη' hpr.le) hRs' hRT1.le
          (mul_nonneg hpr.le (by linarith))
      have e4 : 0 ≤ p.ε * S s := mul_nonneg hε.le h1
      have e5 : 0 ≤ p.α * u s * S s := mul_nonneg (mul_nonneg hα hu') h1
      linarith
    have e3 : ∫ _ in T1..t2, c = 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, ht2def, add_sub_cancel_left,
        div_mul_cancel₀ _ hc.ne']
    have h4 := hT t2 (hT1.trans ht2)
    have h5 := hT T1 hT1
    linarith [h4.1, h4.2.2, h5.2.1]
  rw [hRs1] at hRlim
  exact hSlim.prodMk_nhds hRlim

/-! ### Volume derivatives under the designed controls -/

open Classical in
/-- **Chosen solution of the resistance model.** A pair `(S, R)` with
`IsSolution p u S₀ R₀ S R`, chosen with `Classical.choose` when such a pair exists, and the pair
of zero functions otherwise.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087, Appendix, Theorem 1. -/
noncomputable def solutionPair (p : Params) (u : ℝ → ℝ) (S₀ R₀ : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  if h : ∃ x : (ℝ → ℝ) × (ℝ → ℝ), IsSolution p u S₀ R₀ x.1 x.2 then h.choose
  else (fun _ => 0, fun _ => 0)

/-- **Volume derivatives at the start of treatment.** `volumeDeriv p u S₀ R₀ k` is the
`k`-th derivative within `[0, ∞)` at `t = 0` (`iteratedDerivWithin`) of the volume
`V(t) = S(t) + R(t)`, where `(S, R) = solutionPair p u S₀ R₀`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Appendix, "Theoretical identifiability". -/
noncomputable def volumeDeriv (p : Params) (u : ℝ → ℝ) (S₀ R₀ : ℝ) (k : ℕ) : ℝ :=
  iteratedDerivWithin k
    (fun t => (solutionPair p u S₀ R₀).1 t + (solutionPair p u S₀ R₀).2 t) (Ici 0) 0

/-- **Identifiability data of designed dosing experiments.** The vector
`(Y₀, …, Y₇)` of volume derivatives from the initial state `(S₀, 0)`: `Y₀ = V(0)` and
`Y₁ = V'(0)` under `u ≡ 0`, `Y₂ = V'(0)` under `u ≡ 1`, `Y₃ = V''(0)` under `u ≡ 0`,
`Y₄ = V''(0)` under `u ≡ 1`, `Y₅ = V''(0)` under `u ≡ 2`, `Y₆ = V'''(0)` under `u ≡ 0`, and
`Y₇ = V'''(0)` under `u(t) = t`, each given by `volumeDeriv`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Appendix, "Theoretical identifiability", Eq. (A13). -/
noncomputable def observations (p : Params) (S₀ : ℝ) : Fin 8 → ℝ :=
  ![volumeDeriv p (fun _ => 0) S₀ 0 0, volumeDeriv p (fun _ => 0) S₀ 0 1,
    volumeDeriv p (fun _ => 1) S₀ 0 1, volumeDeriv p (fun _ => 0) S₀ 0 2,
    volumeDeriv p (fun _ => 1) S₀ 0 2, volumeDeriv p (fun _ => 2) S₀ 0 2,
    volumeDeriv p (fun _ => 0) S₀ 0 3, volumeDeriv p (fun t => t) S₀ 0 3]

/-- **The chosen pair solves the system whenever some pair does.** For all parameters `p`, every
control `u` and every initial state `(S₀, R₀)`, if some pair `(S, R)` satisfies
`IsSolution p u S₀ R₀ S R`, then so does `solutionPair p u S₀ R₀`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Appendix, Theorem 1. -/
theorem isSolution_solutionPair {p : Params} {u : ℝ → ℝ} {S₀ R₀ : ℝ} {S R : ℝ → ℝ}
    (h : IsSolution p u S₀ R₀ S R) :
    IsSolution p u S₀ R₀ (solutionPair p u S₀ R₀).1 (solutionPair p u S₀ R₀).2 := by
  have hex : ∃ x : (ℝ → ℝ) × (ℝ → ℝ), IsSolution p u S₀ R₀ x.1 x.2 := ⟨(S, R), h⟩
  unfold solutionPair
  split_ifs
  exact hex.choose_spec

private theorem hasDerivWithinAt_solution {p : Params} {u : ℝ → ℝ} {S₀ R₀ : ℝ}
    {S R : ℝ → ℝ} (h : IsSolution p u S₀ R₀ S R) (hu : Continuous u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt S (fieldS p (u t) (S t) (R t)) (Ici 0) t ∧
      HasDerivWithinAt R (fieldR p (u t) (S t) (R t)) (Ici 0) t := by
  obtain ⟨hSc, hRc, hI⟩ := h
  have hmax : Continuous fun s : ℝ => max s 0 := continuous_id.max continuous_const
  have hmem : ∀ s : ℝ, max s 0 ∈ Ici (0 : ℝ) := fun s => le_max_right s 0
  have hgS : ContinuousOn (fun s => fieldS p (u s) (S s) (R s)) (Ici 0) := by
    have := hu.continuousOn (s := Ici 0)
    unfold fieldS
    fun_prop
  have hgR : ContinuousOn (fun s => fieldR p (u s) (S s) (R s)) (Ici 0) := by
    have := hu.continuousOn (s := Ici 0)
    unfold fieldR
    fun_prop
  have key : ∀ (g F : ℝ → ℝ) (x₀ : ℝ), ContinuousOn g (Ici 0) →
      (∀ τ, 0 ≤ τ → F τ = x₀ + ∫ s in (0 : ℝ)..τ, g s) → HasDerivWithinAt F (g t) (Ici 0) t := by
    intro g F x₀ hg hF
    have hc : Continuous fun s => g (max s 0) := hg.comp_continuous hmax hmem
    have h1 : HasDerivAt (fun τ => x₀ + ∫ s in (0 : ℝ)..τ, g (max s 0)) (g (max t 0)) t :=
      ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_add x₀
    rw [max_eq_left ht] at h1
    refine h1.hasDerivWithinAt.congr_of_mem (fun τ hτ => ?_) ht
    rw [hF τ hτ]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hτ] at hs
    simp only [max_eq_left hs.1]
  exact ⟨key _ S S₀ hgS fun τ hτ => (hI τ hτ).1, key _ R R₀ hgR fun τ hτ => (hI τ hτ).2⟩

private def dFieldS (p : Params) (v v' a a' b b' : ℝ) : ℝ :=
  -(a' + b') * a + (1 - (a + b)) * a' - p.α * v' * a - (p.ε + p.α * v) * a' -
    (p.d * v' * a + p.d * v * a')

private def dFieldR (p : Params) (v v' a a' b b' : ℝ) : ℝ :=
  p.pr * (-(a' + b') * b + (1 - (a + b)) * b') + (p.α * v' * a + (p.ε + p.α * v) * a')

private def ddS (p : Params) (v v' a a' a₁ a₁' b b' b₁ b₁' k : ℝ) : ℝ :=
  -(a₁' + b₁') * a + -(a₁ + b₁) * a' + (-(a' + b') * a₁ + (1 - (a + b)) * a₁') -
    p.α * (k * a') - (p.α * v' * a₁ + (p.ε + p.α * v) * a₁') -
      (p.d * (k * a') + (p.d * v' * a₁ + p.d * v * a₁'))

private def ddR (p : Params) (v v' a a' a₁ a₁' b b' b₁ b₁' k : ℝ) : ℝ :=
  p.pr * (-(a₁' + b₁') * b + -(a₁ + b₁) * b' + (-(a' + b') * b₁ + (1 - (a + b)) * b₁')) +
    (p.α * (k * a') + (p.α * v' * a₁ + (p.ε + p.α * v) * a₁'))

private theorem hasDerivWithinAt_fieldS (p : Params) {f g h : ℝ → ℝ} {f' g' h' : ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t)
    (hh : HasDerivWithinAt h h' s t) :
    HasDerivWithinAt (fun x => fieldS p (f x) (g x) (h x))
      (dFieldS p (f t) f' (g t) g' (h t) h') s t := by
  have := ((((hasDerivWithinAt_const t s (1 : ℝ)).sub (hg.add hh)).mul hg).sub
    (((hasDerivWithinAt_const t s p.ε).add (hf.const_mul p.α)).mul hg)).sub
    ((hf.const_mul p.d).mul hg)
  refine HasDerivWithinAt.congr_deriv (f := fun x => fieldS p (f x) (g x) (h x)) this ?_
  simp only [dFieldS, Pi.add_apply, Pi.sub_apply]
  ring

private theorem hasDerivWithinAt_fieldR (p : Params) {f g h : ℝ → ℝ} {f' g' h' : ℝ}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) (hg : HasDerivWithinAt g g' s t)
    (hh : HasDerivWithinAt h h' s t) :
    HasDerivWithinAt (fun x => fieldR p (f x) (g x) (h x))
      (dFieldR p (f t) f' (g t) g' (h t) h') s t := by
  have := ((((hasDerivWithinAt_const t s (1 : ℝ)).sub (hg.add hh)).const_mul p.pr).mul hh).add
    (((hasDerivWithinAt_const t s p.ε).add (hf.const_mul p.α)).mul hg)
  refine HasDerivWithinAt.congr_deriv (f := fun x => fieldR p (f x) (g x) (h x)) this ?_
  simp only [dFieldR, Pi.add_apply, Pi.sub_apply]
  ring

private theorem hasDerivWithinAt_dFieldS (p : Params) {f g g₁ h h₁ : ℝ → ℝ}
    {k f' g' g₁' h' h₁' : ℝ} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t)
    (hg : HasDerivWithinAt g g' s t) (hg₁ : HasDerivWithinAt g₁ g₁' s t)
    (hh : HasDerivWithinAt h h' s t) (hh₁ : HasDerivWithinAt h₁ h₁' s t) :
    HasDerivWithinAt (fun x => dFieldS p (f x) k (g x) (g₁ x) (h x) (h₁ x))
      (ddS p (f t) f' (g t) g' (g₁ t) g₁' (h t) h' (h₁ t) h₁' k) s t := by
  have T1 := ((hg₁.add hh₁).neg).mul hg
  have T2 := ((hasDerivWithinAt_const t s (1 : ℝ)).sub (hg.add hh)).mul hg₁
  have T3 := hg.const_mul (p.α * k)
  have T4 := ((hasDerivWithinAt_const t s p.ε).add (hf.const_mul p.α)).mul hg₁
  have T5 := (hg.const_mul (p.d * k)).add ((hf.const_mul p.d).mul hg₁)
  have := (((T1.add T2).sub T3).sub T4).sub T5
  refine HasDerivWithinAt.congr_deriv
    (f := fun x => dFieldS p (f x) k (g x) (g₁ x) (h x) (h₁ x)) this ?_
  simp only [ddS, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

private theorem hasDerivWithinAt_dFieldR (p : Params) {f g g₁ h h₁ : ℝ → ℝ}
    {k f' g' g₁' h' h₁' : ℝ} {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t)
    (hg : HasDerivWithinAt g g' s t) (hg₁ : HasDerivWithinAt g₁ g₁' s t)
    (hh : HasDerivWithinAt h h' s t) (hh₁ : HasDerivWithinAt h₁ h₁' s t) :
    HasDerivWithinAt (fun x => dFieldR p (f x) k (g x) (g₁ x) (h x) (h₁ x))
      (ddR p (f t) f' (g t) g' (g₁ t) g₁' (h t) h' (h₁ t) h₁' k) s t := by
  have U1 := ((hg₁.add hh₁).neg).mul hh
  have U2 := ((hasDerivWithinAt_const t s (1 : ℝ)).sub (hg.add hh)).mul hh₁
  have U3 := hg.const_mul (p.α * k)
  have U4 := ((hasDerivWithinAt_const t s p.ε).add (hf.const_mul p.α)).mul hg₁
  have := ((U1.add U2).const_mul p.pr).add (U3.add U4)
  refine HasDerivWithinAt.congr_deriv
    (f := fun x => dFieldR p (f x) k (g x) (g₁ x) (h x) (h₁ x)) this ?_
  simp only [ddR, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

private theorem iter_succ {f g : ℝ → ℝ} (n : ℕ)
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt f (g t) (Ici 0) t) :
    iteratedDerivWithin (n + 1) f (Ici 0) 0 = iteratedDerivWithin n g (Ici 0) 0 := by
  rw [iteratedDerivWithin_succ']
  exact iteratedDerivWithin_congr (fun t ht => (h t ht).derivWithin (uniqueDiffOn_Ici 0 t ht))
    (mem_Ici.2 le_rfl)

private def jA1 (p : Params) (c s : ℝ) : ℝ := fieldS p c s 0

private def jB1 (p : Params) (c s : ℝ) : ℝ := fieldR p c s 0

private def jA2 (p : Params) (c k s : ℝ) : ℝ := dFieldS p c k s (jA1 p c s) 0 (jB1 p c s)

private def jB2 (p : Params) (c k s : ℝ) : ℝ := dFieldR p c k s (jA1 p c s) 0 (jB1 p c s)

private def jet3 (p : Params) (c k s : ℝ) : ℝ :=
  ddS p c k s (jA1 p c s) (jA1 p c s) (jA2 p c k s) 0 (jB1 p c s) (jB1 p c s) (jB2 p c k s) k +
    ddR p c k s (jA1 p c s) (jA1 p c s) (jA2 p c k s) 0 (jB1 p c s) (jB1 p c s)
      (jB2 p c k s) k

private theorem volume_jets (p : Params) {u : ℝ → ℝ} {k : ℝ} (hu : ∀ t, HasDerivAt u k t)
    {s : ℝ} {S R : ℝ → ℝ} (hsol : IsSolution p u s 0 S R) :
    iteratedDerivWithin 0 (fun t => S t + R t) (Ici 0) 0 = s ∧
      iteratedDerivWithin 1 (fun t => S t + R t) (Ici 0) 0 = jA1 p (u 0) s + jB1 p (u 0) s ∧
      iteratedDerivWithin 2 (fun t => S t + R t) (Ici 0) 0 =
        jA2 p (u 0) k s + jB2 p (u 0) k s ∧
      iteratedDerivWithin 3 (fun t => S t + R t) (Ici 0) 0 = jet3 p (u 0) k s := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hS0 : S 0 = s := by simpa using (hsol.2.2 0 le_rfl).1
  have hR0 : R 0 = 0 := by simpa using (hsol.2.2 0 le_rfl).2
  have hd := fun t (ht : t ∈ Ici (0 : ℝ)) => hasDerivWithinAt_solution hsol huc ht
  have hu' : ∀ t, HasDerivWithinAt u k (Ici 0) t := fun t => (hu t).hasDerivWithinAt
  set a1 : ℝ → ℝ := fun t => fieldS p (u t) (S t) (R t) with ha1def
  set b1 : ℝ → ℝ := fun t => fieldR p (u t) (S t) (R t) with hb1def
  set a2 : ℝ → ℝ := fun t => dFieldS p (u t) k (S t) (a1 t) (R t) (b1 t) with ha2def
  set b2 : ℝ → ℝ := fun t => dFieldR p (u t) k (S t) (a1 t) (R t) (b1 t) with hb2def
  have hV : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t => S t + R t) (a1 t + b1 t) (Ici 0) t :=
    fun t ht => (hd t ht).1.add (hd t ht).2
  have ha1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt a1 (a2 t) (Ici 0) t :=
    fun t ht => hasDerivWithinAt_fieldS p (hu' t) (hd t ht).1 (hd t ht).2
  have hb1 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt b1 (b2 t) (Ici 0) t :=
    fun t ht => hasDerivWithinAt_fieldR p (hu' t) (hd t ht).1 (hd t ht).2
  have hV1 : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t => a1 t + b1 t) (a2 t + b2 t) (Ici 0) t :=
    fun t ht => (ha1 t ht).add (hb1 t ht)
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.2 le_rfl
  have ha2 := hasDerivWithinAt_dFieldS p (k := k) (hu' 0) (hd 0 h0).1 (ha1 0 h0) (hd 0 h0).2
    (hb1 0 h0)
  have hb2 := hasDerivWithinAt_dFieldR p (k := k) (hu' 0) (hd 0 h0).1 (ha1 0 h0) (hd 0 h0).2
    (hb1 0 h0)
  have hV2 : HasDerivWithinAt (fun t => a2 t + b2 t) (_ : ℝ) (Ici 0) 0 := ha2.add hb2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hS0, hR0]
  · rw [iter_succ (g := fun t => a1 t + b1 t) 0 hV, iteratedDerivWithin_zero]
    simp only [a1, b1, hS0, hR0, jA1, jB1]
  · rw [iter_succ (g := fun t => a1 t + b1 t) 1 hV,
      iter_succ (g := fun t => a2 t + b2 t) 0 hV1, iteratedDerivWithin_zero]
    simp only [a2, b2, a1, b1, hS0, hR0, jA2, jB2, jA1, jB1]
  · rw [iter_succ (g := fun t => a1 t + b1 t) 2 hV,
      iter_succ (g := fun t => a2 t + b2 t) 1 hV1, iteratedDerivWithin_succ',
      iteratedDerivWithin_zero, hV2.derivWithin (uniqueDiffOn_Ici 0 0 h0)]
    simp only [a2, b2, a1, b1, hS0, hR0, jet3, jA2, jB2, jA1, jB1]

private theorem volumeDeriv_designed {p : Params} (hp : p.Admissible) {u : ℝ → ℝ} {k : ℝ}
    (hu : ∀ t, HasDerivAt u k t) (hu0 : ∀ t, 0 ≤ t → 0 ≤ u t) {s : ℝ} (hs : s ∈ Icc 0 1) :
    volumeDeriv p u s 0 0 = s ∧ volumeDeriv p u s 0 1 = jA1 p (u 0) s + jB1 p (u 0) s ∧
      volumeDeriv p u s 0 2 = jA2 p (u 0) k s + jB2 p (u 0) k s ∧
      volumeDeriv p u s 0 3 = jet3 p (u 0) k s := by
  have huc : Continuous u := continuous_iff_continuousAt.2 fun t => (hu t).continuousAt
  have hU : ∀ T, ∃ U, ∀ t, 0 ≤ t → t ≤ T → |u t| ≤ U := by
    intro T
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := T)).exists_bound_of_continuousOn
      huc.continuousOn
    exact ⟨C, fun t ht htT => by simpa [Real.norm_eq_abs] using hC t ⟨ht, htT⟩⟩
  obtain ⟨hε, hα, hd, hpr⟩ := hp
  obtain ⟨S, R, hsol, -⟩ := exists_solution_mem p hε.le hα hd hpr.le huc.measurable hu0 hU
    (show (s, (0 : ℝ)) ∈ triangle from ⟨hs.1, le_rfl, by simpa using hs.2⟩)
  exact volume_jets p hu (isSolution_solutionPair hsol)

/-- **Closed form of the identifiability data.** Let `p` be admissible (`ε > 0`, `α ≥ 0`,
`d ≥ 0` and `p_r > 0`) and let `0 ≤ S₀ ≤ 1`. Then `Y₀ = S₀`, `Y₁ = S₀ (1 - S₀)`,
`Y₂ = S₀ (1 - S₀) - d S₀`, and `Y₃`, `Y₄`, `Y₅` are `g(0)`, `g(1)`, `g(2)` for

`g(c) = S₀ (1 - S₀ - ε - α c - d c) (1 - 2 S₀ - d c) + (ε + α c) S₀ (p_r - (1 + p_r) S₀)`,

so that `Y₃ = S₀ (1 - S₀) (1 - 2 S₀ - ε (1 - p_r))`. The third derivative `Y₆` is the quartic
`a₁ S₀ + a₂ S₀² + a₃ S₀³ - 6 S₀⁴` with

* `a₁ = 1 - 2 ε + ε² + ε p_r - ε² p_r + ε p_r²`;
* `a₂ = -7 + 7 ε - ε² - 5 ε p_r + ε² p_r - 2 ε p_r²`;
* `a₃ = 12 - 5 ε + 4 ε p_r + ε p_r²`.

Finally, `Y₇ = Y₆ + S₀ (4 d S₀ - 3 d + 2 ε d - α (1 - S₀) (1 - p_r))`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Appendix, "Theoretical identifiability". -/
theorem observations_eq {p : Params} (hp : p.Admissible) {s : ℝ} (hs : s ∈ Icc 0 1) :
    observations p s =
      ![s, s * (1 - s), s * (1 - s) - p.d * s, s * (1 - s) * (1 - 2 * s - p.ε * (1 - p.pr)),
        s * (1 - s - p.ε - p.α - p.d) * (1 - 2 * s - p.d) +
          (p.ε + p.α) * s * (p.pr - (1 + p.pr) * s),
        s * (1 - s - p.ε - 2 * p.α - 2 * p.d) * (1 - 2 * s - 2 * p.d) +
          (p.ε + 2 * p.α) * s * (p.pr - (1 + p.pr) * s),
        s * (1 - 2 * p.ε + p.ε ^ 2 + p.ε * p.pr - p.ε ^ 2 * p.pr + p.ε * p.pr ^ 2) +
          s ^ 2 * (-7 + 7 * p.ε - p.ε ^ 2 - 5 * p.ε * p.pr + p.ε ^ 2 * p.pr -
            2 * p.ε * p.pr ^ 2) + s ^ 3 * (12 - 5 * p.ε + 4 * p.ε * p.pr + p.ε * p.pr ^ 2) -
          6 * s ^ 4,
        s * (1 - 2 * p.ε + p.ε ^ 2 + p.ε * p.pr - p.ε ^ 2 * p.pr + p.ε * p.pr ^ 2) +
          s ^ 2 * (-7 + 7 * p.ε - p.ε ^ 2 - 5 * p.ε * p.pr + p.ε ^ 2 * p.pr -
            2 * p.ε * p.pr ^ 2) + s ^ 3 * (12 - 5 * p.ε + 4 * p.ε * p.pr + p.ε * p.pr ^ 2) -
          6 * s ^ 4 +
          s * (4 * s * p.d - 3 * p.d + 2 * p.ε * p.d - p.α * (1 - s) * (1 - p.pr))] := by
  have nn : ∀ c : ℝ, 0 ≤ c → ∀ t : ℝ, 0 ≤ t → 0 ≤ (fun _ : ℝ => c) t := fun c hc _ _ => hc
  obtain ⟨o0, o1, o3, o6⟩ := volumeDeriv_designed hp (k := 0) (fun _ => hasDerivAt_const _ _)
    (nn 0 le_rfl) hs
  obtain ⟨-, o2, o4, -⟩ := volumeDeriv_designed hp (k := 0) (fun _ => hasDerivAt_const _ _)
    (nn 1 zero_le_one) hs
  obtain ⟨-, -, o5, -⟩ := volumeDeriv_designed hp (k := 0) (fun _ => hasDerivAt_const _ _)
    (nn 2 zero_le_two) hs
  obtain ⟨-, -, -, o7⟩ := volumeDeriv_designed hp (k := 1) (fun _ => hasDerivAt_id' _)
    (fun t ht => ht) hs
  ext i
  fin_cases i <;> simp only [observations, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, o0, o1, o2, o3, o4, o5, o6, o7] <;>
    simp only [jet3, jA2, jB2, jA1, jB1, ddS, ddR, dFieldS, dFieldR, fieldS, fieldR] <;> ring

/-- **Structural identifiability of the induction rate.** Let `p` and `q` be admissible
(`ε > 0`, `α ≥ 0`, `d ≥ 0` and `p_r > 0`), let `d > 0` for `p`, and let `S₀` and `S₀'` lie in
`(0, 1)`. If `observations p S₀ = observations q S₀'`, then `p = q` and `S₀ = S₀'`: the volume
and its first three derivatives at `t = 0` under the controls `u ≡ 0`, `u ≡ 1`, `u ≡ 2` and
`u(t) = t` determine `d`, `ε`, `p_r`, `α` and the initial sensitive fraction. No bound on `p_r`
is used.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Appendix, "Theoretical identifiability", Eqs. (A13)–(A17). -/
theorem identifiable {p q : Params} (hp : p.Admissible) (hq : q.Admissible) (hpd : 0 < p.d)
    {S₀ S₀' : ℝ} (hS : S₀ ∈ Ioo 0 1) (hS' : S₀' ∈ Ioo 0 1)
    (h : observations p S₀ = observations q S₀') : p = q ∧ S₀ = S₀' := by
  rw [observations_eq hp (Ioo_subset_Icc_self hS),
    observations_eq hq (Ioo_subset_Icc_self hS')] at h
  have e0 := congrFun h 0
  have e2 := congrFun h 2
  have e3 := congrFun h 3
  have e4 := congrFun h 4
  have e5 := congrFun h 5
  have e6 := congrFun h 6
  have e7 := congrFun h 7
  simp only [Matrix.cons_val] at e0 e2 e3 e4 e5 e6 e7
  subst e0
  have hs0 : 0 < S₀ := hS.1
  have hs1 : S₀ < 1 := hS.2
  have hd : p.d = q.d := by
    have h1 : p.d * S₀ = q.d * S₀ := by linarith
    exact mul_right_cancel₀ hs0.ne' h1
  have hne : S₀ * q.d ≠ 0 := mul_ne_zero hs0.ne' (hd ▸ hpd.ne')
  have hα : p.α = q.α := by
    have h1 : S₀ * p.d * (p.α + p.d) = S₀ * q.d * (q.α + q.d) := by
      linear_combination (1 / 2) * e5 - e4 + (1 / 2) * e3
    rw [hd] at h1
    have h2 : S₀ * q.d * (p.α - q.α) = 0 := by linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hne)
  have hε : p.ε = q.ε := by
    have h1 : S₀ * p.d * (S₀ - 1 + p.ε) = S₀ * q.d * (S₀ - 1 + q.ε) := by
      linear_combination e7 - e6 - 2 * e4 + (3 / 2) * e3 + (1 / 2) * e5
    rw [hd] at h1
    have h2 : S₀ * q.d * (p.ε - q.ε) = 0 := by linear_combination h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hne)
  have hpr : p.pr = q.pr := by
    rw [hε] at e3
    have h2 : S₀ * (1 - S₀) * q.ε * (p.pr - q.pr) = 0 := by linear_combination e3
    have hne' : S₀ * (1 - S₀) * q.ε ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs0.ne' (by linarith)) hq.1.ne'
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hne')
  exact ⟨Params.ext hε hα hd hpr, rfl⟩

/-- **Well-posedness, eventual resistance and identifiability.** Let `p` be admissible
(`ε > 0`, `α ≥ 0`, `d ≥ 0` and `p_r > 0`). Then:

* for every `umax`, every `u` with `IsDose umax u` and every `(S₀, R₀)` in the triangle `T`,
  a solution from `(S₀, R₀)` exists, any two solutions agree at every `t ≥ 0`, and every
  solution stays in `T` for `t ≥ 0`;
* for every such `u` and every `(S₀, R₀) ∈ T` with `(S₀, R₀) ≠ (0, 0)`, every solution from
  `(S₀, R₀)` tends to `(0, 1)` as `t → ∞`;
* for every control `u`, the zero functions solve the system from `(0, 0)`;
* if `d > 0`, then for every admissible `q` and all `S₀` and `S₀'` in `(0, 1)`,
  `observations p S₀ = observations q S₀'` implies `p = q` and `S₀ = S₀'`.

Source: J. M. Greene, J. L. Gevertz and E. D. Sontag, "Mathematical approach to differentiate
spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical
Cancer Informatics 3 (2019), 1–20, doi:10.1200/CCI.18.00087,
Appendix, Theorems 1 and 2 and "Theoretical identifiability",
Eqs. (A13)–(A17). -/
theorem sensitiveResistant_main {p : Params} (hp : p.Admissible) :
    (∀ (umax : ℝ) (u : ℝ → ℝ), IsDose umax u → ∀ S₀ R₀ : ℝ, (S₀, R₀) ∈ triangle →
      (∃ S R : ℝ → ℝ, IsSolution p u S₀ R₀ S R) ∧
        (∀ S R S' R' : ℝ → ℝ, IsSolution p u S₀ R₀ S R → IsSolution p u S₀ R₀ S' R' →
          ∀ t, 0 ≤ t → S t = S' t ∧ R t = R' t) ∧
        ∀ S R : ℝ → ℝ, IsSolution p u S₀ R₀ S R → ∀ t, 0 ≤ t → (S t, R t) ∈ triangle) ∧
    (∀ (umax : ℝ) (u : ℝ → ℝ), IsDose umax u → ∀ S₀ R₀ : ℝ, (S₀, R₀) ∈ triangle →
      (S₀, R₀) ≠ (0, 0) → ∀ S R : ℝ → ℝ, IsSolution p u S₀ R₀ S R →
        Tendsto (fun t => (S t, R t)) atTop (𝓝 (0, 1))) ∧
    (∀ u : ℝ → ℝ, IsSolution p u 0 0 (fun _ => 0) (fun _ => 0)) ∧
    (0 < p.d → ∀ q : Params, q.Admissible → ∀ S₀ S₀' : ℝ, S₀ ∈ Ioo 0 1 →
      S₀' ∈ Ioo 0 1 → observations p S₀ = observations q S₀' → p = q ∧ S₀ = S₀') :=
  ⟨fun _ _ hu _ _ h₀ => exists_unique_solution hp hu h₀,
    fun _ _ hu _ _ h₀ hne _ _ hsol => tendsto_resistant hp hu h₀ hne hsol,
    isSolution_zero p,
    fun hpd _ hq _ _ hS hS' h => identifiable hp hq hpd hS hS' h⟩

end Domains.Biology.CancerGenomics.InducedDrugResistance
