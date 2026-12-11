/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Saturation in the high-gain STN–GPe energy estimate

The feedback in Eq. (3a) of Detorakis, Chaillet, Palfi and Senova is *inside* the activation.
On the unit interval a zero kernel and a spatially constant initial rate already distinguish
this feedback from an arbitrarily strong quadratic damping term. We construct a global solution
and differentiate the Appendix functional on that solution, not on a test path with an arbitrary
velocity. This concerns Lemma 1's derivative estimate, not the stabilization conclusion of §3.1.

We use the printed `t − θ` in the memory integral. The counterexample has zero delay, so replacing
it by the usual retarded convention `t + θ` has no effect on the calculation.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Neuroscience.STNGPe

open Set Filter
open scoped NNReal BigOperators

/-- At any real input `u`, the normalized sigmoid is `(1 + tanh u)/2`.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, §3.1 (activation class);
this particular activation is chosen here. -/
def sigmoid (u : ℝ) : ℝ := (1 + Real.tanh u) / 2

private theorem tanh_derivative (u : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh u ^ 2) u := by
  have heq : Real.tanh = fun t => Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  simpa only [← sq, Real.cosh_sq_sub_sinh_sq] using
    (Real.hasDerivAt_sinh u).fun_div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'

/-- The activation on the whole real line takes values strictly between zero and one, is strictly
increasing, and has derivative in `(0,1/2]` everywhere, attaining `1/2` at zero.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, §3.1 and Appendix Lemma 1
(activation hypotheses); the bounds for this concrete choice are derived here. -/
theorem sigmoid_properties : (∀ u, sigmoid u ∈ Ioo 0 1) ∧ StrictMono sigmoid ∧
    (∀ u, deriv sigmoid u ∈ Ioc 0 (1 / 2)) ∧ deriv sigmoid 0 = 1 / 2 := by
  have hd (u : ℝ) : deriv sigmoid u = 1 / Real.cosh u ^ 2 / 2 :=
    (((tanh_derivative u).const_add 1).div_const 2).deriv
  have hb (u : ℝ) : deriv sigmoid u ∈ Ioc 0 (1 / 2) := by
    rw [hd]
    have hc : 1 ≤ Real.cosh u ^ 2 := by nlinarith [Real.one_le_cosh u]
    exact ⟨by positivity, by linarith [(div_le_one (by positivity : 0 < Real.cosh u ^ 2)).2 hc]⟩
  refine ⟨fun u => ⟨?_, ?_⟩, strictMono_of_deriv_pos (fun u => (hb u).1), hb, ?_⟩
  · unfold sigmoid
    linarith [Real.neg_one_lt_tanh u]
  · unfold sigmoid
    linarith [Real.tanh_lt_one u]
  · simp [hd]

/-- On `[0,1]` let `i=0,1` denote STN and GPe, with unit time constants and illumination,
zero external inputs and STN target `1/2`. For real gain `k`, absolute rates `z i r t`, weights
`w i j r s` and presynaptic delays `d j r s`, the velocity is `−zᵢ + S(inputᵢ)` where the input
sums `∫ wᵢⱼ(r,s) zⱼ(s,t−dⱼ(r,s)) ds` and subtracts `k(z₀−1/2)` only for STN. This expression
uses totalized interval integrals; all integrands in the example are integrable.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Eqs. (2), (3a)–(3b),
specialized to the stated spatial domain, constants and sigmoid. -/
def fieldRhs (w : Fin 2 → Fin 2 → ℝ → ℝ → ℝ) (d : Fin 2 → ℝ → ℝ → ℝ) (k : ℝ)
    (z : Fin 2 → ℝ → ℝ → ℝ) (i : Fin 2) (r t : ℝ) : ℝ :=
  -z i r t + sigmoid ((∑ j, ∫ s in (0 : ℝ)..1, w i j r s * z j s (t - d j r s)) -
    if i = 0 then k * (z i r t - 1 / 2) else 0)

/-- For real gain `k`, kernel `w` and delay `d`, `z` solves the two unit-interval rate equations
if at each `r ∈ [0,1]`, each population and every real time its time derivative is `fieldRhs`.
The counterexample constructs a solution on all real times, in particular all forward times.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Eq. (3). -/
def IsFieldSolution (w : Fin 2 → Fin 2 → ℝ → ℝ → ℝ) (d : Fin 2 → ℝ → ℝ → ℝ) (k : ℝ)
    (z : Fin 2 → ℝ → ℝ → ℝ) : Prop :=
  ∀ i r, r ∈ Icc 0 1 → ∀ t, HasDerivAt (z i r) (fieldRhs w d k z i r t) t

/-- For two unit time constants, deviations `x` on `[0,1]`, spatial memory weights `β`, delays `d`
and time `t`, the functional is half the sum of the spatial squared deviations plus the weighted
integrals of `xᵢ(s,t−θ)²` over `−dᵢ(r,s) ≤ θ ≤ 0` and over both spatial variables. Integrals
are totalized; nonnegative delays and positive weights give the source convention.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Appendix Lemma 1,
display before (A4a). -/
def energy (d : Fin 2 → ℝ → ℝ → ℝ) (β : Fin 2 → ℝ → ℝ) (x : Fin 2 → ℝ → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  (∑ i, ∫ r in (0 : ℝ)..1, (x i r t) ^ 2) / 2 +
    ∑ i, ∫ r in (0 : ℝ)..1, β i r * (∫ s in (0 : ℝ)..1,
      ∫ θ in -(d i r s)..0, (x i s (t - θ)) ^ 2)

/-- The right-hand side of the Appendix derivative inequality on `[0,1]`, for two populations
with unit leaks, STN damping `γ`, GPe damping zero, deviations `x`, delays `d`, weights `β`,
Young weights `λ` and row-square majorants `b`. Each current square is multiplied by minus
`1 + γᵢ − ∫βᵢ − (1/2)∑ⱼ bᵢⱼ/λᵢⱼ`; the delayed square integral by minus `βᵢ − (1/2)∑ⱼ λᵢⱼ`.
The expression is total; the estimate under test takes positive weights and (A5) majorants.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Appendix Lemma 1,
unnumbered inequality between (A4b) and (A5), with indices as printed there. -/
def estimateRhs (d : Fin 2 → ℝ → ℝ → ℝ) (β : Fin 2 → ℝ → ℝ)
    (lam b : Fin 2 → Fin 2 → ℝ → ℝ) (γ : ℝ) (x : Fin 2 → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -(∑ i, ∫ r in (0 : ℝ)..1, (1 + (if i = 0 then γ else 0) - (∫ s in (0 : ℝ)..1, β i s) -
    (∑ j, b i j r / lam i j r) / 2) * (x i r t) ^ 2) -
  ∑ i, ∫ r in (0 : ℝ)..1, (β i r - (∑ j, lam i j r) / 2) *
    (∫ s in (0 : ℝ)..1, (x i s (t - d i r s)) ^ 2)

/-- At gain `k` and proposed damping `γ`, this is the Appendix estimate restricted to zero
kernels and delays, all auxiliary weights one, and equilibrium `(1/2,1/2)`. Every global field
solution with initial rates in the sigmoid range on `[0,1]` must satisfy `V′(t) ≤ estimateRhs`
at every `t ≥ 0` where `V` has the given derivative. The unit majorants satisfy (A5) for zero
kernels. This is an assertion to be tested, not an assumption that it holds.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Appendix Lemma 1,
(A4)–(A5) and footnote 4. -/
def UnitWeightEstimate (k γ : ℝ) : Prop :=
  ∀ z, IsFieldSolution 0 0 k z → (∀ i r, r ∈ Icc 0 1 → z i r 0 ∈ range sigmoid) →
    ∀ t ≥ 0, ∀ v, HasDerivAt (energy 0 1 (fun i r s => z i r s - 1 / 2)) v t →
      v ≤ estimateRhs 0 1 1 1 γ (fun i r s => z i r s - 1 / 2) t

private def velocity (k u : ℝ) : ℝ := -u - Real.tanh (k * u) / 2

private theorem exists_trajectory (k : ℝ≥0) (a : ℝ) :
    ∃ x : ℝ → ℝ, x 0 = a ∧ ∀ t, HasDerivAt x (velocity k (x t)) t := by
  have hd (u : ℝ) : HasDerivAt (velocity k)
      (-1 - (1 / Real.cosh (k * u) ^ 2 * k) / 2) u := by
    exact (hasDerivAt_id u).neg.sub
      (((tanh_derivative (k * u)).comp u (hasDerivAt_const_mul (k : ℝ))).div_const 2)
  have hl : LipschitzWith (1 + k) (velocity k) := by
    apply lipschitzWith_of_nnNorm_deriv_le (fun u => (hd u).differentiableAt)
    intro u
    change ‖deriv (velocity k) u‖ ≤ (↑(1 + k : ℝ≥0) : ℝ)
    have hq : 0 ≤ 1 / Real.cosh (k * u) ^ 2 * (k : ℝ) / 2 := by positivity
    rw [(hd u).deriv, Real.norm_eq_abs, abs_of_nonpos (by linarith only [hq])]
    have hc : 1 ≤ Real.cosh (k * u) ^ 2 := by nlinarith [Real.one_le_cosh (k * u)]
    have hle := (div_le_one (by positivity : 0 < Real.cosh (k * u) ^ 2)).2 hc
    change -(-1 - 1 / Real.cosh (k * u) ^ 2 * (k : ℝ) / 2) ≤ 1 + (k : ℝ)
    have hp : 1 / Real.cosh (k * u) ^ 2 * (k : ℝ) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_right hle k.2).trans_eq (one_mul _)
    have hhalf := (div_le_div_of_nonneg_right hp (by norm_num : (0 : ℝ) ≤ 2)).trans
      (half_le_self k.2)
    calc
      _ = 1 + 1 / Real.cosh (k * u) ^ 2 * (k : ℝ) / 2 := by ring
      _ ≤ _ := add_le_add_left hhalf 1
  exact (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
    (fun _ => velocity k) 0 a (1 + k) (hl.continuous.comp continuous_snd) (fun _ => hl)).exists

/-- For every nonnegative gain there is a global solution of the zero-kernel, zero-delay field
on `[0,1]`, initially `(3/4,1/2)` everywhere, with both initial rates in the sigmoid range.
About `(1/2,1/2)` its unit-weight energy has derivative `−1/16 − tanh(k/4)/8` at zero, while
the proposed right-hand side at zero is `(1−γ)/16` for every real `γ`.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Eq. (3) and Appendix
Lemma 1; the solution specialization and both evaluations are derived here. -/
theorem exists_saturation_witness (k : ℝ≥0) :
    ∃ z, IsFieldSolution 0 0 k z ∧
      (∀ i r, z i r 0 = if i = 0 then 3 / 4 else 1 / 2) ∧
      (∀ i r, r ∈ Icc 0 1 → z i r 0 ∈ range sigmoid) ∧
      HasDerivAt (energy 0 1 (fun i r s => z i r s - 1 / 2))
        (-(1 / 16) - Real.tanh (k / 4) / 8) 0 ∧
      ∀ γ, estimateRhs 0 1 1 1 γ (fun i r s => z i r s - 1 / 2) 0 = (1 - γ) / 16 := by
  obtain ⟨x, hx, hder⟩ := exists_trajectory k (1 / 4)
  let z (i : Fin 2) (_r t : ℝ) : ℝ := if i = 0 then x t + 1 / 2 else 1 / 2
  have hi (i : Fin 2) (r : ℝ) : z i r 0 = if i = 0 then 3 / 4 else 1 / 2 := by
    fin_cases i <;> norm_num [z, hx]
  refine ⟨z, ?_, hi, ?_, ?_, ?_⟩
  · intro i r _ t
    fin_cases i
    · convert (hder t).add_const (1 / 2) using 1 <;>
        simp [fieldRhs, z, sigmoid, velocity, Real.tanh_neg]
      ring
    · simpa [z, fieldRhs, sigmoid] using (hasDerivAt_const t (1 / 2 : ℝ))
  · intro i r _
    rw [hi i r]
    split
    · refine ⟨Real.artanh (1 / 2), ?_⟩
      norm_num [sigmoid, Real.tanh_artanh (by norm_num : (1 / 2 : ℝ) ∈ Ioo (-1) 1)]
    · exact ⟨0, by norm_num [sigmoid]⟩
  · have hE : energy 0 1 (fun i r s => z i r s - 1 / 2) = (fun t => (x t) ^ 2 / 2) := by
      funext t
      simp [energy, Fin.sum_univ_two, z, intervalIntegral.integral_const]
    rw [hE]
    apply (((hder 0).pow 2).div_const 2).congr_deriv
    rw [hx]
    simp [velocity, div_eq_mul_inv]
    ring
  · intro γ
    norm_num [estimateRhs, Fin.sum_univ_two, z, hx, intervalIntegral.integral_const]
    ring

/-- For every nonnegative feedback gain `k` and real damping `γ`, if the unit-weight estimate
holds for the admissible zero-kernel field, then `γ ≤ 2 + 2 tanh(k/4) < 4`.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Appendix Lemma 1;
this necessary bound on its damping coefficient is derived here. -/
theorem damping_le_of_unitWeightEstimate (k : ℝ≥0) {γ : ℝ} (h : UnitWeightEstimate k γ) :
    γ ≤ 2 + 2 * Real.tanh (k / 4) ∧ 2 + 2 * Real.tanh (k / 4) < 4 := by
  obtain ⟨z, hz, -, ha, hd, hr⟩ := exists_saturation_witness k
  have hle := h z hz ha 0 le_rfl _ hd
  rw [hr] at hle
  constructor <;> linarith [Real.tanh_lt_one (k / 4)]

/-- No real-valued damping coefficient on nonnegative gains tends to positive infinity and
satisfies the Appendix derivative estimate even just on the zero-kernel, zero-delay, unit-weight
field for every gain. This refutes the gain estimate, not stabilization of the neural field.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Appendix Lemma 1;
the counterexample to the claimed divergence is derived here. -/
theorem not_exists_divergent_damping :
    ¬ ∃ γ : ℝ≥0 → ℝ, Tendsto γ atTop atTop ∧ ∀ k : ℝ≥0, UnitWeightEstimate k (γ k) := by
  rintro ⟨γ, hlim, hest⟩
  obtain ⟨k, hk⟩ := (hlim.eventually_ge_atTop (4 : ℝ)).exists
  obtain ⟨h₁, h₂⟩ := damping_le_of_unitWeightEstimate k (hest k)
  exact (not_lt_of_ge hk) (h₁.trans_lt h₂)

/-- For a nonnegative gain, consider any global homogeneous STN deviation `x` with the GPe
at equilibrium, zero coupling and zero delays. If `x′ = −x − tanh(kx)/2` at every time,
then `x(t)² ≤ x(0)² exp(−2t)` at every nonnegative time. This decay bound for the very same
saturated example does not require a gain-divergent energy coefficient.

Sources: Detorakis et al., https://doi.org/10.3389/fnins.2015.00237, Eq. (3); this decay bound
for the homogeneous uncoupled specialization is derived here. -/
theorem homogeneous_sq_le_exp (k : ℝ≥0) {x : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-x t - Real.tanh (k * x t) / 2) t) {t : ℝ} (ht : 0 ≤ t) :
    x t ^ 2 ≤ x 0 ^ 2 * Real.exp (-(2 * t)) := by
  have hd (s : ℝ) : HasDerivAt (fun u => (x u) ^ 2 * Real.exp (2 * u))
      (-(x s * Real.tanh (k * x s)) * Real.exp (2 * s)) s := by
    apply (((hx s).fun_pow 2).mul ((hasDerivAt_const_mul (2 : ℝ)).exp)).congr_deriv
    ring
  have hs (s : ℝ) : 0 ≤ x s * Real.tanh (k * x s) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    rcases le_total 0 (x s) with hp | hn
    · exact mul_nonneg hp (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg k.2 hp))
        (Real.cosh_pos _).le)
    · have harg : (k : ℝ) * x s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.2 hn
      have hsin : Real.sinh (k * x s) ≤ 0 := by
        simpa using Real.sinh_le_sinh.mpr harg
      exact mul_nonneg_of_nonpos_of_nonpos hn (div_nonpos_of_nonpos_of_nonneg hsin
        (Real.cosh_pos _).le)
  have hanti := antitone_of_hasDerivAt_nonpos hd (fun s =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hs s)) (Real.exp_pos _).le)
  have he : x t ^ 2 * Real.exp (2 * t) ≤ x 0 ^ 2 := by simpa using hanti ht
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  exact he

end Domains.Biology.Neuroscience.STNGPe
