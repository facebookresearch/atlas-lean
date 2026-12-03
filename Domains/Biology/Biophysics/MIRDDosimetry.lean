/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ConstantInputRelaxation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UnitInterval
import Domains.Biology.Biophysics.CompartmentKinetics
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# MIRD absorbed dose and time-integrated activity

The Medical Internal Radiation Dose (MIRD) formalism writes the mean absorbed dose to a target
region $r_T$ from a radiopharmaceutical as $D(r_T) = \sum_S \tilde A(r_S)\, S(r_T \leftarrow r_S)$.
The time-integrated activity $\tilde A(r_S) = \int_0^\infty A(r_S, t)\,dt$ of each source region
(`timeIntegratedActivity`) is the pharmacokinetic factor, and the S value
$S(r_T \leftarrow r_S) = \Delta\,\phi(r_T \leftarrow r_S) / M(r_T)$ (`sValue`), built from the
mean energy $\Delta$ emitted per decay, the absorbed fraction $\phi(r_T \leftarrow r_S) \in [0, 1]$
and the target mass $M(r_T)$, is the physical and anatomical one. `absorbedDose` takes the sum as
its definition: absorbed dose as energy imparted per unit mass, $D = d\bar\varepsilon / dm$, is
the physics this formula rests on and is not modelled here.

When a fraction $f_S$ of the administered activity $A_0$ is taken up at once by $r_S$ and then
cleared mono-exponentially at the effective rate $\lambda_e = \lambda_B + \lambda_P$ (biological
clearance plus physical decay), $\tilde A(r_S) = f_S A_0 / \lambda_e = f_S A_0 T_e / \log 2$, and
the half-lives $T = \log 2 / \lambda$ (`halfLife`) satisfy $1 / T_e = 1 / T_B + 1 / T_P$, so the
effective half-life $T_e$ is shorter than both $T_B$ and $T_P$.

## Main definitions

* `timeIntegratedActivity`: $\tilde A = \int_0^\infty A(t)\,dt$.
* `sValue`: $S(r_T \leftarrow r_S) = \Delta\,\phi(r_T \leftarrow r_S) / M(r_T)$.
* `absorbedDose`: $D(r_T) = \sum_S \tilde A(r_S)\, S(r_T \leftarrow r_S)$.

## Main results

* `timeIntegratedActivity_monoExponential`: the time-integrated activity of a mono-exponential
  activity curve, and the harmonic relation between the half-lives.
* `absorbedDose_timeIntegratedActivity_monoExponential`: the dose as a sum of source
  contributions $\tilde A\,\Delta\,\phi / M$, and the time-integrated activity of a source region
  with mono-exponential clearance.

## References

* G. Sgouros, L. Bodei, M. R. McDevitt and J. R. Nedrow, *Radiopharmaceutical therapy in cancer:
  clinical advances and challenges*, Nat. Rev. Drug Discov. 19 (2020), 589–608, Box 1 (Eqs. 1–3)
  and Box 2.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory

namespace Domains.Biology.Biophysics.MIRDDosimetry

open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)

variable {σ τ : Type*}

/-- **MIRD time-integrated activity.** For a source region whose activity at time `t` after
administration is `A t` (decays per unit time), the time-integrated activity is
$\tilde A = \int_0^\infty A(t)\,dt$, the integral of `A` over `(0, ∞)`. As for every Bochner
integral, it is `0` when `A` is not integrable on `(0, ∞)`.

Source: G. Sgouros, L. Bodei, M. R. McDevitt and J. R. Nedrow, *Radiopharmaceutical therapy in
cancer: clinical advances and challenges*, Nat. Rev. Drug Discov. 19 (2020), 589–608, Box 1,
Eq. 3. -/
noncomputable def timeIntegratedActivity (A : ℝ → ℝ) : ℝ := ∫ t in Ioi 0, A t

/-- **MIRD S value.** For the mean energy `Δ` emitted per decay, absorbed fractions
`φ rT rS ∈ [0, 1]` (the fraction of the energy emitted in source region `rS` that is absorbed in
target region `rT`) and target masses `M rT`, the S value of `rT` from `rS` is
$S(r_T \leftarrow r_S) = \Delta\,\phi(r_T \leftarrow r_S) / M(r_T)$. With the convention
`x / 0 = 0` it is `0` when `M rT = 0`.

Source: G. Sgouros, L. Bodei, M. R. McDevitt and J. R. Nedrow, *Radiopharmaceutical therapy in
cancer: clinical advances and challenges*, Nat. Rev. Drug Discov. 19 (2020), 589–608, Box 1 and
its figure. -/
noncomputable def sValue (Δ : ℝ) (φ : τ → σ → unitInterval) (M : τ → ℝ) (rT : τ) (rS : σ) : ℝ :=
  Δ * φ rT rS / M rT

/-- **MIRD mean absorbed dose.** For finitely many source regions `rS` with activities
`A rS t` at time `t` after administration, the mean energy `Δ` emitted per decay, absorbed
fractions `φ rT rS ∈ [0, 1]` and target masses `M rT`, the mean absorbed dose to target region
`rT` is $D(r_T) = \sum_S \tilde A(r_S)\, S(r_T \leftarrow r_S)$, the sum over all source regions
of the time-integrated activity (`timeIntegratedActivity`) times the S value (`sValue`). This sum
is the definition, as the MIRD formalism writes the dose; it is not derived from absorbed dose as
energy imparted per unit mass, $D = d\bar\varepsilon / dm$. With activities in becquerels and
time in seconds, `Δ` in joules and masses in kilograms, the dose is in grays.

Source: G. Sgouros, L. Bodei, M. R. McDevitt and J. R. Nedrow, *Radiopharmaceutical therapy in
cancer: clinical advances and challenges*, Nat. Rev. Drug Discov. 19 (2020), 589–608, Box 1
(Eqs. 1–3) and Box 2 (the sum over sources). -/
noncomputable def absorbedDose [Fintype σ] (A : σ → ℝ → ℝ) (Δ : ℝ) (φ : τ → σ → unitInterval)
    (M : τ → ℝ) (rT : τ) : ℝ :=
  ∑ rS, timeIntegratedActivity (A rS) * sValue Δ φ M rT rS

/- The half-life at rate `k` is `log 2 / k`: this is the half-life in terms of clearance and
volume (`halfLife_elimRate`) at clearance `k` and unit volume, whose elimination rate `k / 1` is
`k`. -/
private lemma halfLife_eq_log_two_div (k : ℝ) : halfLife k = log 2 / k := by
  have h := MathlibExt.Biology.Biophysics.CompartmentKinetics.halfLife_elimRate k 1
  rwa [MathlibExt.Biology.Biophysics.CompartmentKinetics.elimRate, div_one, mul_one] at h

/- Mono-exponential clearance: if `A t = f_S A₀ e^{-(λ_B + λ_P) t}` for `t > 0`, with rates
`λ_B, λ_P > 0`, then `A` is integrable on `(0, ∞)`, its integral over `[0, T]` tends to
`f_S A₀ / λ_e` as `T → ∞`, `Ã = f_S A₀ / λ_e = f_S A₀ T_e / log 2` with `λ_e = λ_B + λ_P`, and
the half-lives satisfy `1 / T_e = 1 / T_B + 1 / T_P`, `T_e < T_B` and `T_e < T_P`. -/
theorem timeIntegratedActivity_monoExponential {A : ℝ → ℝ} {fS A₀ lamB lamP : ℝ} (hB : 0 < lamB)
    (hP : 0 < lamP) (hA : ∀ t, 0 < t → A t = fS * A₀ * exp (-(lamB + lamP) * t)) :
    IntegrableOn A (Ioi 0) ∧
      Tendsto (fun T ↦ ∫ t in (0)..T, A t) atTop (𝓝 (fS * A₀ / (lamB + lamP))) ∧
      timeIntegratedActivity A = fS * A₀ / (lamB + lamP) ∧
      timeIntegratedActivity A = fS * A₀ * halfLife (lamB + lamP) / log 2 ∧
      (halfLife (lamB + lamP))⁻¹ = (halfLife lamB)⁻¹ + (halfLife lamP)⁻¹ ∧
      halfLife (lamB + lamP) < halfLife lamB ∧ halfLife (lamB + lamP) < halfLife lamP := by
  have hk : 0 < lamB + lamP := add_pos hB hP
  have hlog : 0 < log 2 := log_pos one_lt_two
  have hEq : EqOn A (fun t ↦ fS * A₀ * exp (-(lamB + lamP) * t)) (Ioi 0) := fun t ht ↦ hA t ht
  have hint : IntegrableOn A (Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hk) 0).const_mul (fS * A₀))
      hEq.symm measurableSet_Ioi
  have hTIA : timeIntegratedActivity A = fS * A₀ / (lamB + lamP) := by
    rw [timeIntegratedActivity, setIntegral_congr_fun measurableSet_Ioi hEq, integral_const_mul,
      integral_exp_mul_Ioi (neg_neg_of_pos hk) 0, mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]
  refine ⟨hint, ?_, hTIA, ?_, ?_, ?_, ?_⟩
  · rw [← hTIA]
    exact intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  · rw [hTIA, halfLife_eq_log_two_div]
    field_simp
  · simp only [halfLife_eq_log_two_div, inv_div, add_div]
  · rw [halfLife_eq_log_two_div, halfLife_eq_log_two_div]
    exact div_lt_div_of_pos_left hlog hB (lt_add_of_pos_right lamB hP)
  · rw [halfLife_eq_log_two_div, halfLife_eq_log_two_div]
    exact div_lt_div_of_pos_left hlog hP (lt_add_of_pos_left lamP hB)

/-- **MIRD absorbed dose and time-integrated activity under mono-exponential clearance.**
Let the source regions `σ` be finite, let `A rS t` be the activity in source region `rS` at time
`t` after administration, `Δ` the mean energy emitted per decay, `φ rT rS ∈ [0, 1]` the absorbed
fractions and `M rT` the target masses; write $D$ for the mean absorbed dose (`absorbedDose`),
$\tilde A$ for the time-integrated activity (`timeIntegratedActivity`) and
$T = \log 2 / \lambda$ for the half-life at rate $\lambda$ (`halfLife`). Then:

1. for every target region $r_T$,
    $D(r_T) = \sum_S \tilde A(r_S)\,\Delta\,\phi(r_T \leftarrow r_S) / M(r_T)$: the
    contributions of the source regions add, each being its time-integrated activity times the
    mean energy $\Delta\,\phi(r_T \leftarrow r_S)$ absorbed in $r_T$ per decay in $r_S$, divided
    by the target mass (with `x / 0 = 0` when $M(r_T) = 0$);
2. for every source region $r_S$, all real $f_S$ and $A_0$ (in the model $0 \le f_S \le 1$ is
    the fraction of the administered activity $A_0$ taken up by $r_S$) and all rates
    $\lambda_B > 0$ (biological clearance) and $\lambda_P > 0$ (physical decay), if
    $A(r_S, t) = f_S A_0 e^{-\lambda_e t}$ for all $t > 0$, where
    $\lambda_e = \lambda_B + \lambda_P$, then, with the half-lives $T_B$, $T_P$ and $T_e$ of
    $\lambda_B$, $\lambda_P$ and $\lambda_e$:
    * $A(r_S, \cdot)$ is integrable on `(0, ∞)`, and $\int_0^T A(r_S, t)\,dt$ tends to
      $f_S A_0 / \lambda_e$ as $T \to \infty$;
    * $\tilde A(r_S) = f_S A_0 / \lambda_e = f_S A_0 T_e / \log 2$;
    * $1 / T_e = 1 / T_B + 1 / T_P$, and $T_e < T_B$ and $T_e < T_P$.

Source: G. Sgouros, L. Bodei, M. R. McDevitt and J. R. Nedrow, *Radiopharmaceutical therapy in
cancer: clinical advances and challenges*, Nat. Rev. Drug Discov. 19 (2020), 589–608, Box 1
(Eqs. 1–3, and the mono-exponential time–activity curve and the S value in its figure) and Box 2
(the sum over sources). -/
theorem absorbedDose_timeIntegratedActivity_monoExponential [Fintype σ] (A : σ → ℝ → ℝ) (Δ : ℝ)
    (φ : τ → σ → unitInterval) (M : τ → ℝ) :
    (∀ rT, absorbedDose A Δ φ M rT = ∑ rS, timeIntegratedActivity (A rS) * Δ * φ rT rS / M rT) ∧
    ∀ (rS : σ) (fS A₀ lamB lamP : ℝ), 0 < lamB → 0 < lamP →
      (∀ t, 0 < t → A rS t = fS * A₀ * exp (-(lamB + lamP) * t)) →
      IntegrableOn (A rS) (Ioi 0) ∧
      Tendsto (fun T ↦ ∫ t in (0)..T, A rS t) atTop (𝓝 (fS * A₀ / (lamB + lamP))) ∧
      timeIntegratedActivity (A rS) = fS * A₀ / (lamB + lamP) ∧
      timeIntegratedActivity (A rS) = fS * A₀ * halfLife (lamB + lamP) / log 2 ∧
      (halfLife (lamB + lamP))⁻¹ = (halfLife lamB)⁻¹ + (halfLife lamP)⁻¹ ∧
      halfLife (lamB + lamP) < halfLife lamB ∧ halfLife (lamB + lamP) < halfLife lamP :=
  ⟨fun rT ↦ Finset.sum_congr rfl fun rS _ ↦ by rw [sValue]; ring,
    fun _ _ _ _ _ hB hP hA ↦ timeIntegratedActivity_monoExponential hB hP hA⟩

end Domains.Biology.Biophysics.MIRDDosimetry
