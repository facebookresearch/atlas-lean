/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Uniqueness of the Fourier coefficients of integrable functions on a circle

Continuous test functions are uniform limits of trigonometric polynomials. To pass from
continuous tests to set indicators, approximate in the finite measure with density $|f|$.
-/

public section

namespace AddCircle

open MeasureTheory Measure Set Submodule Filter ContinuousLinearMap
open scoped ENNReal Topology

variable {T : ℝ} [Fact (0 < T)]

private theorem integral_mul_zero_of_coeff_zero {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (h : ∀ n, fourierCoeff f n = 0)
    (v : C(AddCircle T, ℂ)) : ∫ x, v x * f x ∂haarAddCircle = 0 := by
  let m : Measure (AddCircle T) := haarAddCircle
  let F := (memLp_one_iff_integrable.mpr hf).toLp f
  let P := (mul ℂ ℂ).lpPairing m 1 ∞ F
  let L := P.comp (ContinuousMap.toLp ∞ m ℂ)
  have eval (g : C(AddCircle T, ℂ)) : L g = ∫ x, g x * f x ∂m := by
    rw [show L g = P (ContinuousMap.toLp ∞ m ℂ g) from rfl,
      ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(memLp_one_iff_integrable.mpr hf).coeFn_toLp,
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) m g] with x hx hy
    change F x * (ContinuousMap.toLp ∞ m ℂ g) x = g x * f x
    change F x = f x at hx
    rw [hy, hx, mul_comm]
  have hker : span ℂ (range (@fourier T)) ≤ L.ker := by
    apply span_le.mpr
    rintro g ⟨n, rfl⟩
    change L (fourier n) = 0
    rw [eval]
    simpa only [fourierCoeff, neg_neg, smul_eq_mul] using h (-n)
  have hd : (⊤ : Submodule ℂ C(AddCircle T, ℂ)) ≤ L.ker := by
    rw [← span_fourier_closure_eq_top (T := T)]
    exact Submodule.topologicalClosure_minimal _ hker L.isClosed_ker
  exact (eval v).symm.trans (hd (Submodule.mem_top : v ∈ ⊤))

/-- **Vanishing Fourier coefficients detect the zero integrable function.** Fix a period
$T>0$ and normalized Haar measure $m$ on $G=\mathbb R/T\mathbb Z$. Let $f:G\to\mathbb C$ be
integrable. If $\int_G e^{-2\pi i nx/T} f(x)\,dm(x)=0$ for every integer $n$, then $f=0$
almost everywhere for $m$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11B, result 11.43,
p. 359, https://measure.axler.net/. Axler uses the unit circle and integrable classes;
the additive-coordinate statement for representatives of any positive period is derived here. -/
theorem ae_eq_zero_of_integrable_of_fourierCoeff_zero {f : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (h : ∀ n, fourierCoeff f n = 0) : f =ᵐ[haarAddCircle] 0 := by
  let m : Measure (AddCircle T) := haarAddCircle
  let ν := m.withDensity (fun x ↦ ‖f x‖ₑ)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hf.hasFiniteIntegral.ne
  apply hf.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs _
  let u : AddCircle T → ℂ := s.indicator (fun _ ↦ 1)
  have hu : Integrable u ν := (integrable_const (1 : ℂ)).indicator hs
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g, hg, -⟩ := hu.exists_boundedContinuous_integral_sub_le hε
  have htest : (∫ x, g x * f x ∂m) = 0 := integral_mul_zero_of_coeff_zero hf h g.toContinuousMap
  have hgi : Integrable (fun x ↦ g x * f x) m := hf.bdd_mul g.continuous.aestronglyMeasurable
    (.of_forall fun x ↦ g.norm_coe_le_norm x)
  have hui : Integrable (fun x ↦ u x * f x) m := by
    convert hf.indicator hs using 1
    ext x; by_cases hx : x ∈ s <;> simp [u, hx]
  have huval : ∫ x, u x * f x ∂m = ∫ x in s, f x ∂m := by
    rw [← integral_indicator hs]
    congr with x; by_cases hx : x ∈ s <;> simp [u, hx]
  rw [integral_withDensity_eq_integral_toReal_smul₀ hf.aestronglyMeasurable.eNorm
    (.of_forall fun _ ↦ eNorm_lt_top) (fun x ↦ ‖u x - g x‖)] at hg
  rw [zero_add, ← huval, ← sub_zero (∫ x, u x * f x ∂m), ← htest, ← integral_sub hui hgi]
  apply (norm_integral_le_integral_norm _).trans
  change (∫ x, ‖u x * f x - g x * f x‖ ∂m) ≤ ε
  simp only [← sub_mul, norm_mul]
  simpa only [toReal_eNorm, smul_eq_mul, mul_comm ‖f _‖] using hg

/-- **Fourier coefficients distinguish integrable functions up to null sets.** On a circle
of period $T>0$ with normalized Haar measure, let $f,g$ be integrable complex functions.
Their Fourier coefficient functions agree on all of $\mathbb Z$ if and only if the functions
are equal almost everywhere. The Fourier coefficient at $n$ uses the character of index $-n$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11B, the paragraph
before result 11.43, p. 359, https://measure.axler.net/. The converse is invariance of the
integral under almost-everywhere equality; the formulation for representatives is derived here. -/
theorem fourierCoeff_eq_iff_ae_eq_of_integrable {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle) :
    fourierCoeff f = fourierCoeff g ↔ f =ᵐ[haarAddCircle] g := by
  refine ⟨fun h ↦ ?_, fourierCoeff_congr_ae⟩
  rw [← sub_ae_eq_zero]
  apply ae_eq_zero_of_integrable_of_fourierCoeff_zero (hf.sub hg)
  intro n
  simp only [fourierCoeff, Pi.sub_apply, smul_sub,
    integral_sub (hf.fourier_smul _) (hg.fourier_smul _)]
  exact sub_eq_zero.mpr (congrFun h n)

/-- **Reconstruction from finitely many Fourier modes in $L^1$.** Let $f$ be complex
integrable on the circle of period $T>0$ with normalized Haar measure, and $S$ a finite
set of integers. If $\widehat f(n)=0$ for $n\notin S$, then $f(x)$ agrees almost everywhere
with $\sum_{n\in S}\widehat f(n)e^{2\pi i nx/T}$, including when $S$ is empty.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §11B, result 11.43,
p. 359, https://measure.axler.net/. The finite-spectrum reconstruction is derived here from
uniqueness and the Fourier coefficients of the characters. -/
theorem ae_eq_sum_fourier_of_coeff_zero_off {f : AddCircle T → ℂ} (hf : Integrable f haarAddCircle)
    (s : Finset ℤ) (h : ∀ n ∉ s, fourierCoeff f n = 0) :
    f =ᵐ[haarAddCircle] fun x ↦ ∑ n ∈ s, fourierCoeff f n * fourier n x := by
  let g (n : ℤ) (x : AddCircle T) := fourierCoeff f n * fourier n x
  have hg (n : ℤ) : Integrable (g n) haarAddCircle :=
    Continuous.integrable_of_hasCompactSupport (by dsimp [g]; fun_prop) (.of_compactSpace _)
  have hsum : Integrable (∑ n ∈ s, g n) haarAddCircle := integrable_finsetSum' _ (fun n _ ↦ hg n)
  suffices hh : f =ᵐ[haarAddCircle] ∑ n ∈ s, g n by
    filter_upwards [hh] with x hx
    simpa only [Finset.sum_apply, g] using hx
  apply (fourierCoeff_eq_iff_ae_eq_of_integrable hf hsum).mp
  rw [fourierCoeff.sum s g (fun n _ ↦ hg n)]
  funext k
  simp only [Finset.sum_apply, g, fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]
  by_cases hk : k ∈ s <;> simp [hk, h]

end AddCircle
