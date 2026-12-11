/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Biophysics.GouyChapman
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Domains.Biology.Biophysics.MembraneCable
import Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Debye screening near a charged plane in an electrolyte

For a symmetric monovalent electrolyte with bulk number density `n₀ > 0` of each ion sign,
charge magnitude `qₑ > 0`, temperature `T > 0`, Boltzmann constant `k > 0` and absolute solvent
permittivity `ε > 0`, the linearized Poisson–Boltzmann equation about a charged plane at `x = 0`
has Debye length `D` (the prerequisite's `debye`), exponential profiles
`A exp (-x / D) + B exp (x / D)`, screened potential `(σ D / ε) exp (-x / D)` and screened field
`(σ / ε) exp (-x / D)`.

## Main results

* `Domains.Physics.debye_screening`: the Debye length satisfies `D > 0` with
  `D ^ 2 = ε * k * T / (2 * n₀ * qₑ ^ 2)`; the nonlinear right-hand side equals the `sinh`
  form with cubic remainder `O (φ ^ 3)`; a function solves the linearized equation on
  `[0, ∞)` exactly when it agrees there with some exponential profile
  `A exp (-x / D) + B exp (x / D)` (with a derivative witness in both directions), and such
  a profile is bounded exactly when the growing coefficient vanishes; the bounded solution
  with Gauss's boundary condition is the screened potential, whose negated derivative is
  the screened field; both tend to zero at infinity.
* Private exponential helpers give the derivatives and smoothness of the scaled
  exponentials `C * exp (t / D)` and `C * exp (-t / D)`; decaying-exponential derivatives
  reuse `Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance.hasDerivAt_diffusePotential`.
* Private remainder helpers: a mean-value polynomial bound turning a derivative estimate
  `|F'| ≤ K * |t| ^ n` on `|t| ≤ 1` into `|F u| ≤ K * |u| ^ (n + 1)` on `|u| ≤ 1`, a bound
  `|cosh t| ≤ exp 1` on `|t| ≤ 1`, and the cubic `sinh` bound behind the `O (φ ^ 3)`
  remainder.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 7-4, Eqs. (7.30)–(7.39),
https://www.feynmanlectures.caltech.edu/II_07.html.
-/

open Asymptotics Filter Set Topology
open WantedExt.Biology.Biophysics.GouyChapmanWanted

namespace Domains.Physics

/-- Mean-value polynomial bound: if `F 0 = 0`, `F` has derivative `F'` everywhere, and
`|F' t| ≤ K * |t| ^ n` whenever `|t| ≤ 1`, then `|F u| ≤ K * |u| ^ (n + 1)` whenever
`|u| ≤ 1`. The cases `u = 0`, `u > 0` and `u < 0` use the mean value theorem on `[0, u]`
or `[u, 0]`. -/
private theorem abs_le_of_hasDerivAt_bound {F F' : ℝ → ℝ} {K : ℝ} {n : ℕ}
    (hK : 0 ≤ K) (hF0 : F 0 = 0) (hd : ∀ t, HasDerivAt F (F' t) t)
    (hb : ∀ t, |t| ≤ 1 → |F' t| ≤ K * |t| ^ n) {u : ℝ} (hu : |u| ≤ 1) :
    |F u| ≤ K * |u| ^ (n + 1) := by
  have hcont : ∀ a b : ℝ, ContinuousOn F (Icc a b) :=
    fun a b t _ => ((hd t).continuousAt).continuousWithinAt
  have hdiff : ∀ a b : ℝ, DifferentiableOn ℝ F (Ioo a b) :=
    fun a b t _ => ((hd t).differentiableAt).differentiableWithinAt
  have key : ∀ c : ℝ, F u = F' c * u → |c| ≤ 1 → |c| ≤ |u| →
      |F u| ≤ K * |u| ^ (n + 1) := by
    intro c hFc hc1 hcle
    have hpow : |c| ^ n ≤ |u| ^ n := by gcongr
    calc |F u| = |F' c * u| := by rw [hFc]
      _ = |F' c| * |u| := abs_mul _ _
      _ ≤ (K * |c| ^ n) * |u| :=
        mul_le_mul_of_nonneg_right (hb c hc1) (abs_nonneg u)
      _ ≤ (K * |u| ^ n) * |u| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hK) (abs_nonneg u)
      _ = K * |u| ^ (n + 1) := by ring
  rcases lt_trichotomy u 0 with hneg | hzero | hpos
  · obtain ⟨c, hcmem, hceq⟩ := exists_deriv_eq_slope F hneg (hcont u 0) (hdiff u 0)
    have hu0 : u ≠ 0 := ne_of_lt hneg
    have hder : deriv F c = F' c := (hd c).deriv
    rw [hder, hF0, zero_sub, zero_sub] at hceq
    rw [neg_div_neg_eq] at hceq
    have hFc : F u = F' c * u := (div_eq_iff hu0).mp hceq.symm
    have hc0 : c < 0 := hcmem.2
    have hc1 : |c| ≤ 1 := by
      rw [abs_of_neg hc0]
      calc -c ≤ -u := by linarith [hcmem.1]
        _ = |u| := (abs_of_neg hneg).symm
        _ ≤ 1 := hu
    have hcle : |c| ≤ |u| := by
      rw [abs_of_neg hc0, abs_of_neg hneg]
      linarith [hcmem.1]
    exact key c hFc hc1 hcle
  · subst hzero
    simp [hF0]
  · obtain ⟨c, hcmem, hceq⟩ := exists_deriv_eq_slope F hpos (hcont 0 u) (hdiff 0 u)
    have hu0 : u ≠ 0 := ne_of_gt hpos
    have hder : deriv F c = F' c := (hd c).deriv
    rw [hder, hF0, sub_zero, sub_zero] at hceq
    have hFc : F u = F' c * u := (div_eq_iff hu0).mp hceq.symm
    have hcu1 : u ≤ 1 := by
      calc u = |u| := (abs_of_pos hpos).symm
        _ ≤ 1 := hu
    have hc1 : |c| ≤ 1 := by
      rw [abs_of_pos hcmem.1]
      exact le_trans hcmem.2.le hcu1
    have hcle : |c| ≤ |u| := by
      rw [abs_of_pos hcmem.1, abs_of_pos hpos]
      exact hcmem.2.le
    exact key c hFc hc1 hcle

/-- On `|t| ≤ 1`, `|cosh t| ≤ exp 1`: both `exp t` and `exp (-t)` are at most `exp 1`. -/
private theorem abs_cosh_le_exp_one {t : ℝ} (ht : |t| ≤ 1) :
    |Real.cosh t| ≤ Real.exp 1 := by
  have h1 : Real.exp t ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (le_trans (le_abs_self t) ht)
  have h2 : Real.exp (-t) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by linarith [(abs_le.mp ht).1])
  have hcosh : 0 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    positivity
  rw [abs_of_nonneg hcosh, Real.cosh_eq]
  linarith

/-- Cubic bound for `sinh`: on `|u| ≤ 1`, `|sinh u - u| ≤ exp 1 * |u| ^ 3`, by applying
`abs_le_of_hasDerivAt_bound` to `sinh`, then `cosh - 1`, then `sinh - id`. -/
private theorem abs_sinh_sub_id_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.sinh u - u| ≤ Real.exp 1 * |u| ^ 3 := by
  have hK : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have hA : ∀ v : ℝ, |v| ≤ 1 → |Real.sinh v| ≤ Real.exp 1 * |v| ^ 1 := by
    intro v hv
    have h := abs_le_of_hasDerivAt_bound (F := Real.sinh) (F' := Real.cosh) (n := 0)
      hK Real.sinh_zero (fun t => Real.hasDerivAt_sinh t)
      (fun t ht => by simpa using abs_cosh_le_exp_one ht) hv
    simpa using h
  have hB : ∀ v : ℝ, |v| ≤ 1 → |Real.cosh v - 1| ≤ Real.exp 1 * |v| ^ 2 := by
    intro v hv
    have hd2 : ∀ t, HasDerivAt (fun x => Real.cosh x - 1) (Real.sinh t) t := by
      intro t
      exact ((Real.hasDerivAt_cosh t).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv
        (sub_zero (Real.sinh t))
    have h0 : (fun x => Real.cosh x - 1) 0 = 0 := by simp [Real.cosh_zero]
    have h := abs_le_of_hasDerivAt_bound (F := fun x => Real.cosh x - 1)
      (F' := Real.sinh) (n := 1) hK h0 hd2 (fun t ht => hA t ht) hv
    simpa using h
  have hd3 : ∀ t, HasDerivAt (fun x => Real.sinh x - x) (Real.cosh t - 1) t := by
    intro t
    exact (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have h0 : (fun x => Real.sinh x - x) 0 = 0 := by simp [Real.sinh_zero]
  have h := abs_le_of_hasDerivAt_bound (F := fun x => Real.sinh x - x)
    (F' := fun t => Real.cosh t - 1) (n := 2) hK h0 hd3 (fun t ht => hB t ht) hu
  simpa using h

/-- `t ↦ C * exp (-t / D)` is `C²` on the whole line. -/
private theorem contDiff_const_mul_exp_neg_div (C D : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => C * Real.exp (-t / D)) := by
  have h : ContDiff ℝ 2 (fun t : ℝ => -t / D) := contDiff_id.neg.div_const D
  have hm := ContDiff.const_smul C h.exp
  simpa [smul_eq_mul] using hm

/-- `t ↦ C * exp (t / D)` is `C²` on the whole line. -/
private theorem contDiff_const_mul_exp_div (C D : ℝ) :
    ContDiff ℝ 2 (fun t : ℝ => C * Real.exp (t / D)) := by
  have h : ContDiff ℝ 2 (fun t : ℝ => t / D) := contDiff_id.div_const D
  have hm := ContDiff.const_smul C h.exp
  simpa [smul_eq_mul] using hm

open MathlibExt.Biology.Biophysics.MembraneCable
  Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance in
/-- **Debye screening near a charged plane.** Debye screening of a charged plane in a symmetric
monovalent electrolyte. The bulk number density of each ion sign is `n₀ > 0`, the charge magnitude
is `qₑ > 0`, the temperature and Boltzmann constant are positive, and `ε > 0` is the absolute
solvent permittivity. The plane at zero has arbitrary surface charge `σ`; the electrolyte occupies
`x ≥ 0`, while `x < 0` is field-free. The model imposes Gauss's boundary condition
`-φ'(0⁺) = σ / ε` on the electrostatic potential `φ`.

The nonlinear Poisson–Boltzmann equation is `φ'' = rhs φ`, with the exponential RHS below,
equivalently `2 qₑ n₀ / ε * sinh(qₑ φ / (k T))`. Its expansion is `φ / D² + O(φ³)` as the scalar
potential tends to zero, where `D` is the prerequisite's Debye length. Every C² solution of the
linearized equation on the half-line is `A exp(-x/D) + B exp(x/D)`, bounded exactly when `B = 0`. On
`x ≥ 0`, the unique bounded solution with this boundary condition is `φ(x) = (σ D / ε) exp(-x/D)`,
and its electric field is `E(x) = -φ'(x) = (σ / ε) exp(-x/D)`. Both tend to zero as `x → +∞`.
Derivatives are taken within the half-line, so the derivative at zero is the right derivative.

These are exact statements about the linearized model. The qualitative small-potential
condition `|qₑ φ| ≪ k T` motivates the approximation; no numerical cutoff is asserted.

The cited source gives the first-order equation and decaying profile with the vacuum permittivity
as coefficient. It does not prove the cubic remainder estimate stated here; this model allows any
positive constant solvent permittivity.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 7-4, Eqs. (7.30)–(7.39),
https://www.feynmanlectures.caltech.edu/II_07.html. -/
public theorem debye_screening {n₀ qₑ T k ε σ : ℝ}
    (hn₀ : 0 < n₀) (hqₑ : 0 < qₑ) (hT : 0 < T) (hk : 0 < k) (hε : 0 < ε) :
    let D := debye qₑ ε k T n₀
    let rhs : ℝ → ℝ := fun v =>
      -(qₑ * n₀ / ε) * (Real.exp (-qₑ * v / (k * T)) - Real.exp (qₑ * v / (k * T)))
    let Sol : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      ContDiffOn ℝ 2 φ (Ici 0) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ (φ' x) (Ici 0) x) ∧
        (∀ x ≥ 0, HasDerivWithinAt φ' (φ x / D ^ 2) (Ici 0) x)
    let Bounded : (ℝ → ℝ) → Prop := fun φ => ∃ M : ℝ, ∀ x ≥ 0, |φ x| ≤ M
    let profile : ℝ → ℝ → ℝ → ℝ := fun A B x =>
      A * Real.exp (-x / D) + B * Real.exp (x / D)
    let potential : ℝ → ℝ := fun x => σ * D / ε * Real.exp (-x / D)
    let field : ℝ → ℝ := fun x => σ / ε * Real.exp (-x / D)
    let BVP : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun φ φ' =>
      Sol φ φ' ∧ Bounded φ ∧ -φ' 0 = σ / ε
    (0 < D ∧ D ^ 2 = ε * k * T / (2 * n₀ * qₑ ^ 2)) ∧
    (∀ v : ℝ, rhs v = 2 * qₑ * n₀ / ε * Real.sinh (qₑ * v / (k * T))) ∧
    ((fun v : ℝ => rhs v - v / D ^ 2) =O[𝓝 0] fun v : ℝ => v ^ 3) ∧
    (∀ φ : ℝ → ℝ, (∃ φ', Sol φ φ') ↔ ∃ A B : ℝ, EqOn φ (profile A B) (Ici 0)) ∧
    (∀ A B : ℝ, Bounded (profile A B) ↔ B = 0) ∧
    BVP potential (fun x => -field x) ∧
    (∀ φ φ' : ℝ → ℝ, BVP φ φ' →
      EqOn φ potential (Ici 0) ∧ EqOn (fun x => -φ' x) field (Ici 0)) ∧
    Tendsto potential atTop (𝓝 0) ∧ Tendsto field atTop (𝓝 0) := by
  intro D rhs Sol Bounded profile potential field BVP
  have harg : 0 < ε * k * T / (2 * qₑ ^ 2 * n₀) := by positivity
  have hD : 0 < D := by
    change 0 < debye qₑ ε k T n₀
    unfold debye
    exact Real.sqrt_pos.2 harg
  have hDsq : D ^ 2 = ε * k * T / (2 * n₀ * qₑ ^ 2) := by
    change (debye qₑ ε k T n₀) ^ 2 = _
    unfold debye
    rw [Real.sq_sqrt harg.le]
    ring
  have hrhs : ∀ v : ℝ, rhs v = 2 * qₑ * n₀ / ε * Real.sinh (qₑ * v / (k * T)) := by
    intro v
    change -(qₑ * n₀ / ε) * (Real.exp (-qₑ * v / (k * T)) - Real.exp (qₑ * v / (k * T))) =
      2 * qₑ * n₀ / ε * Real.sinh (qₑ * v / (k * T))
    have hargeq : -qₑ * v / (k * T) = -(qₑ * v / (k * T)) := by ring
    rw [Real.sinh_eq, hargeq]
    ring
  have hD0 : D ≠ 0 := ne_of_gt hD
  have hrm : 0 < D ^ 2 := sq_pos_of_pos hD
  have hlength : lengthConstant (D ^ 2) 1 = D := by
    unfold lengthConstant
    rw [div_one, Real.sqrt_sq hD.le]
  have hchar : charResistance (D ^ 2) 1 = D := by
    unfold charResistance
    rw [mul_one, Real.sqrt_sq hD.le]
  refine ⟨⟨hD, hDsq⟩, hrhs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Cubic remainder of the nonlinear right-hand side.
    have hqₑ0 : qₑ ≠ 0 := ne_of_gt hqₑ
    have hk0 : k ≠ 0 := ne_of_gt hk
    have hT0 : T ≠ 0 := ne_of_gt hT
    have hn₀0 : n₀ ≠ 0 := ne_of_gt hn₀
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hkT0 : k * T ≠ 0 := mul_ne_zero hk0 hT0
    have hdecomp : ∀ v : ℝ, rhs v - v / D ^ 2 =
        (2 * qₑ * n₀ / ε) * (Real.sinh (qₑ * v / (k * T)) - qₑ * v / (k * T)) := by
      intro v
      rw [hrhs v]
      have h2 : v / D ^ 2 = (2 * qₑ * n₀ / ε) * (qₑ * v / (k * T)) := by
        rw [hDsq]
        field_simp
      rw [h2]
      ring
    have ha : 0 < qₑ / (k * T) := by positivity
    have hmem : Ioo (-(1 / (qₑ / (k * T)))) (1 / (qₑ / (k * T))) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (neg_lt_zero.mpr (by positivity)) (by positivity)
    refine Asymptotics.IsBigO.of_bound
      (|2 * qₑ * n₀ / ε| * Real.exp 1 * (qₑ / (k * T)) ^ 3) ?_
    filter_upwards [hmem] with v hv
    have habs : |v| < 1 / (qₑ / (k * T)) := abs_lt.mpr (mem_Ioo.mp hv)
    have haw : |qₑ * v / (k * T)| ≤ 1 := by
      have h1 : qₑ * |v| < k * T := by
        have h2 : |v| < (k * T) / qₑ := by
          rw [← one_div_div]
          exact habs
        calc qₑ * |v| < qₑ * ((k * T) / qₑ) := mul_lt_mul_of_pos_left h2 hqₑ
          _ = k * T := by field_simp
      rw [abs_div, abs_mul, abs_of_pos hqₑ, abs_of_pos (mul_pos hk hT),
        div_le_one (mul_pos hk hT)]
      exact h1.le
    have hcube := abs_sinh_sub_id_le (u := qₑ * v / (k * T)) haw
    have hexp : |qₑ * v / (k * T)| = (qₑ / (k * T)) * |v| := by
      rw [abs_div, abs_mul, abs_of_pos hqₑ, abs_of_pos (mul_pos hk hT)]
      ring
    simp only [norm_pow, Real.norm_eq_abs, hdecomp v, abs_mul]
    calc |2 * qₑ * n₀ / ε| * |Real.sinh (qₑ * v / (k * T)) - qₑ * v / (k * T)|
        ≤ |2 * qₑ * n₀ / ε| * (Real.exp 1 * |qₑ * v / (k * T)| ^ 3) :=
          mul_le_mul_of_nonneg_left hcube (abs_nonneg _)
      _ = (|2 * qₑ * n₀ / ε| * Real.exp 1 * (qₑ / (k * T)) ^ 3) * |v| ^ 3 := by
          rw [hexp, mul_pow]
          ring
  · -- Every `C²` solution is a growing/decaying exponential profile.
    intro φ
    constructor
    · rintro ⟨φ', hSol⟩
      obtain ⟨-, h₁, h₂⟩ := hSol
      have hSS : IsSteadyState (D ^ 2) 1 (Ici 0) φ (fun x => -φ' x) :=
        ⟨fun x hx => by simpa using h₁ x hx, fun x hx => (h₂ x hx).fun_neg⟩
      refine ⟨(φ 0 - D * φ' 0) / 2, (φ 0 + D * φ' 0) / 2, ?_⟩
      intro x hx
      have hx0 : 0 ≤ x := hx
      have hVx := ((hSS.mono Icc_subset_Ici_self).eq_cable_Icc hrm one_pos
        ⟨hx0, le_rfl⟩).1
      rw [cableVoltage, hlength, hchar] at hVx
      simp only [Real.cosh_eq, Real.sinh_eq, ← neg_div] at hVx
      change φ x = (φ 0 - D * φ' 0) / 2 * Real.exp (-x / D) +
        (φ 0 + D * φ' 0) / 2 * Real.exp (x / D)
      linear_combination hVx
    · rintro ⟨A, B, hEq⟩
      have hC : ContDiffOn ℝ 2 (profile A B) (Ici 0) := by
        have hA : ContDiffOn ℝ 2 (fun t : ℝ => A * Real.exp (-t / D)) (Ici 0) :=
          (contDiff_const_mul_exp_neg_div A D).contDiffOn
        have hB : ContDiffOn ℝ 2 (fun t : ℝ => B * Real.exp (t / D)) (Ici 0) :=
          (contDiff_const_mul_exp_div B D).contDiffOn
        have h := hA.add hB
        change ContDiffOn ℝ 2
          (fun x => A * Real.exp (-x / D) + B * Real.exp (x / D)) (Ici 0)
        exact h
      have h1 : ∀ x ≥ 0, HasDerivWithinAt (profile A B)
          ((fun x => -(A / D) * Real.exp (-x / D) + B / D * Real.exp (x / D)) x)
          (Ici 0) x := by
        intro x hx
        have hA : HasDerivAt (fun t => A * Real.exp (-t / D))
            (A * (-Real.exp (-x / D) / D)) x :=
          (hasDerivAt_diffusePotential A D x).congr_deriv (by ring)
        have hB : HasDerivAt (fun t => B * Real.exp (t / D))
            (B * (Real.exp (x / D) / D)) x := by
          have h := hasDerivAt_diffusePotential B (-D) x
          have hfun : (fun t => B * Real.exp (t / D)) = diffusePotential B (-D) := by
            funext t
            rw [diffusePotential, neg_div_neg_eq]
          rw [hfun]
          exact h.congr_deriv (by rw [neg_div_neg_eq]; ring)
        have h := hA.add hB
        have hder : A * (-Real.exp (-x / D) / D) + B * (Real.exp (x / D) / D)
            = -(A / D) * Real.exp (-x / D) + B / D * Real.exp (x / D) := by ring
        change HasDerivWithinAt
          (fun t => A * Real.exp (-t / D) + B * Real.exp (t / D))
          (-(A / D) * Real.exp (-x / D) + B / D * Real.exp (x / D)) (Ici 0) x
        exact (h.congr_deriv hder).hasDerivWithinAt
      have h2 : ∀ x ≥ 0, HasDerivWithinAt
          (fun x => -(A / D) * Real.exp (-x / D) + B / D * Real.exp (x / D))
          ((profile A B) x / D ^ 2) (Ici 0) x := by
        intro x hx
        have hA : HasDerivAt (fun t => (-(A / D)) * Real.exp (-t / D))
            ((-(A / D)) * (-Real.exp (-x / D) / D)) x :=
          (hasDerivAt_diffusePotential (-(A / D)) D x).congr_deriv (by ring)
        have hB : HasDerivAt (fun t => (B / D) * Real.exp (t / D))
            ((B / D) * (Real.exp (x / D) / D)) x := by
          have h := hasDerivAt_diffusePotential (B / D) (-D) x
          have hfun : (fun t => (B / D) * Real.exp (t / D)) =
              diffusePotential (B / D) (-D) := by
            funext t
            rw [diffusePotential, neg_div_neg_eq]
          rw [hfun]
          exact h.congr_deriv (by rw [neg_div_neg_eq]; ring)
        have h := hA.add hB
        have hder : (-(A / D)) * (-Real.exp (-x / D) / D) +
              (B / D) * (Real.exp (x / D) / D)
            = (A * Real.exp (-x / D) + B * Real.exp (x / D)) / D ^ 2 := by
          field_simp
        change HasDerivWithinAt
          (fun t => -(A / D) * Real.exp (-t / D) + B / D * Real.exp (t / D))
          ((A * Real.exp (-x / D) + B * Real.exp (x / D)) / D ^ 2) (Ici 0) x
        exact (h.congr_deriv hder).hasDerivWithinAt
      refine ⟨fun x => -(A / D) * Real.exp (-x / D) + B / D * Real.exp (x / D),
        hC.congr hEq, ?_, ?_⟩
      · intro x hx
        have hxmem : x ∈ Ici (0 : ℝ) := hx
        exact (h1 x hx).congr_of_eventuallyEq_of_mem
          hEq.eventuallyEq_nhdsWithin hxmem
      · intro x hx
        have hxmem : x ∈ Ici (0 : ℝ) := hx
        have hval : (profile A B) x / D ^ 2 = φ x / D ^ 2 := by rw [hEq hxmem]
        exact (h2 x hx).congr_deriv hval
  · -- A profile is bounded exactly when the growing coefficient vanishes.
    intro A B
    constructor
    · intro hBd
      by_contra hBne
      obtain ⟨M, hM⟩ := hBd
      have hBpos : 0 < |B| := abs_pos.mpr hBne
      have hBabs0 : |B| ≠ 0 := ne_of_gt hBpos
      set L : ℝ := (|M| + |A| + 1) / |B| + 1 with hLdef
      have hL1 : 1 < L := by
        rw [hLdef]
        have hpos : 0 < (|M| + |A| + 1) / |B| :=
          div_pos (by positivity) hBpos
        linarith
      have hL0 : 0 < L := by linarith
      set x : ℝ := D * Real.log L with hxdef
      have hx0 : 0 ≤ x := by
        rw [hxdef]
        exact mul_nonneg hD.le (Real.log_pos hL1).le
      have hexp : Real.exp (x / D) = L := by
        rw [hxdef]
        have h : D * Real.log L / D = Real.log L := by field_simp
        rw [h, Real.exp_log hL0]
      have hMbound := hM x hx0
      have htri : |B * Real.exp (x / D)| - |A * Real.exp (-x / D)| ≤
          |profile A B x| := by
        have h := abs_sub_abs_le_abs_sub (B * Real.exp (x / D))
          (-(A * Real.exp (-x / D)))
        rw [abs_neg] at h
        have heq : B * Real.exp (x / D) - -(A * Real.exp (-x / D))
            = profile A B x := by
          change _ = A * Real.exp (-x / D) + B * Real.exp (x / D)
          ring
        rw [heq] at h
        exact h
      have hBterm : |B * Real.exp (x / D)| = |B| * L := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _), hexp]
      have hAterm : |A * Real.exp (-x / D)| ≤ |A| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have he : Real.exp (-x / D) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0) hD.le)
        calc |A| * Real.exp (-x / D) ≤ |A| * 1 :=
              mul_le_mul_of_nonneg_left he (abs_nonneg A)
          _ = |A| := mul_one _
      have hBL : |B| * L = |M| + |A| + 1 + |B| := by
        rw [hLdef]
        field_simp
      have hfin : |B| * L ≤ M + |A| := by linarith [htri, hMbound, hBterm, hAterm]
      rw [hBL] at hfin
      have habsM := le_abs_self M
      have hBnn := abs_nonneg B
      linarith
    · intro hB0
      subst hB0
      refine ⟨|A|, fun x hx => ?_⟩
      have hEq : profile A 0 x = diffusePotential A D x := by
        change A * Real.exp (-x / D) + 0 * Real.exp (x / D) = diffusePotential A D x
        rw [diffusePotential]
        ring
      rw [hEq]
      exact abs_diffusePotential_le A hD hx
  · -- The screened potential solves the boundary value problem.
    have hε0 : ε ≠ 0 := ne_of_gt hε
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have hC : ContDiffOn ℝ 2 (fun t : ℝ => σ * D / ε * Real.exp (-t / D))
          (Ici 0) :=
          (contDiff_const_mul_exp_neg_div (σ * D / ε) D).contDiffOn
      exact hC
    · intro x hx
      have hA : HasDerivAt (fun t => (σ * D / ε) * Real.exp (-t / D))
          ((σ * D / ε) * (-Real.exp (-x / D) / D)) x :=
        (hasDerivAt_diffusePotential (σ * D / ε) D x).congr_deriv (by ring)
      have hder : (σ * D / ε) * (-Real.exp (-x / D) / D) = -field x := by
        change (σ * D / ε) * (-Real.exp (-x / D) / D) =
          -(σ / ε * Real.exp (-x / D))
        field_simp
      exact (hA.congr_deriv hder).hasDerivWithinAt
    · intro x hx
      have hA : HasDerivAt (fun t => (σ / ε) * Real.exp (-t / D))
          ((σ / ε) * (-Real.exp (-x / D) / D)) x :=
        (hasDerivAt_diffusePotential (σ / ε) D x).congr_deriv (by ring)
      have hneg := hA.neg
      have hder : -((σ / ε) * (-Real.exp (-x / D) / D)) =
          potential x / D ^ 2 := by
        change -((σ / ε) * (-Real.exp (-x / D) / D)) =
          (σ * D / ε * Real.exp (-x / D)) / D ^ 2
        field_simp
      exact (hneg.congr_deriv hder).hasDerivWithinAt
    · refine ⟨|σ * D / ε|, fun x hx => ?_⟩
      have hEq : potential x = diffusePotential (σ * D / ε) D x := by
        change σ * D / ε * Real.exp (-x / D) = diffusePotential (σ * D / ε) D x
        rw [diffusePotential]
      rw [hEq]
      exact abs_diffusePotential_le _ hD hx
    · change -(-(σ / ε * Real.exp (-0 / D))) = σ / ε
      simp only [neg_neg, neg_zero, zero_div, Real.exp_zero, mul_one]
  · -- Uniqueness: every bounded solution with the boundary field is the profile.
    intro φ φ' hBVP
    obtain ⟨⟨-, h₁, h₂⟩, hBd, hbc⟩ := hBVP
    have hSS : IsSteadyState (D ^ 2) 1 (Ici 0) φ (fun x => -φ' x) :=
      ⟨fun x hx => by simpa using h₁ x hx, fun x hx => (h₂ x hx).fun_neg⟩
    have hExp := hSS.eq_exp_of_bounded hrm one_pos hBd
    rw [hchar, hlength] at hExp
    obtain ⟨hV0, hVI⟩ := hExp
    have hφ0 : φ 0 = D * (σ / ε) := by
      have hV0' : φ 0 = D * -φ' 0 := hV0
      rw [hbc] at hV0'
      exact hV0'
    constructor
    · intro x hx
      have hx0 : 0 ≤ x := hx
      have hVx := (hVI x hx0).1
      change φ x = σ * D / ε * Real.exp (-x / D)
      rw [hVx, hφ0, ← neg_div]
      ring
    · intro x hx
      have hx0 : 0 ≤ x := hx
      have hIx := (hVI x hx0).2
      change -φ' x = σ / ε * Real.exp (-x / D)
      have hIx' : -φ' x = -φ' 0 * Real.exp (-(x / D)) := hIx
      rw [hIx', hbc, ← neg_div]
  · -- The potential decays at infinity.
    change Tendsto (diffusePotential (σ * D / ε) D) atTop (𝓝 0)
    exact tendsto_diffusePotential _ hD
  · -- The field decays at infinity.
    change Tendsto (diffusePotential (σ / ε) D) atTop (𝓝 0)
    exact tendsto_diffusePotential _ hD

end Domains.Physics
