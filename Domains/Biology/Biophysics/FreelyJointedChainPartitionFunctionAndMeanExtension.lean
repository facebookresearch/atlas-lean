/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FreelyJointedChainIntegralExpInner
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp


/-!
# Partition function and mean extension of the freely jointed chain

`WantedExt.Biology.Biophysics.FreelyJointedChainWanted.langevin` is the Langevin function,
`WantedExt.Biology.Biophysics.FreelyJointedChainWanted.partitionFunction` is the configuration
integral, and `WantedExt.Biology.Biophysics.FreelyJointedChainWanted.meanExtension` is the
Boltzmann-weighted extension.

## Main results

`WantedExt.Biology.Biophysics.FreelyJointedChainWanted.partitionFunction_and_meanExtension`
evaluates the partition function, identifies its logarithmic derivative, and proves the
Langevin force–extension law for positive Boltzmann constant, temperature, and segment length,
a unit force direction, and every real force. The proof factors the product integral and
uses the moment-generating-function derivative; evenness handles zero force.

Sources: W. Kuhn and F. Grün, "Beziehungen zwischen elastischen Konstanten und
Dehnungsdoppelbrechung hochelastischer Stoffe", Kolloid-Z. 101 (1942) 248–271; the derivation
as stated in A. Tokmakoff, *Concepts in Biophysical Chemistry* (open textbook, University of
Chicago), Section 9.3. The factor `4π` and the cases of zero and negative force are proved here.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.FreelyJointedChainWanted

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace

/-- The Langevin function `L(φ) = coth φ - 1/φ`, extended by `L(0) = 0`. -/
noncomputable def langevin (φ : ℝ) : ℝ :=
  if φ = 0 then 0 else Real.cosh φ / Real.sinh φ - 1 / φ

/-- The partition function `q(f) = ∫_{(S²)^n} exp (φ ∑_i u_i · e) dσ^{⊗n}` of `n` segments of
length `ℓ` under the force `f` along the unit vector `e`, with `φ = f ℓ / (k_B T)`. -/
noncomputable def partitionFunction (n : ℕ) (kB T ℓ : ℝ) (e : EuclideanSpace ℝ (Fin 3))
    (f : ℝ) : ℝ :=
  ∫ u : Fin n → Sphere, Real.exp (f * ℓ / (kB * T) * ∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫)
    ∂(Measure.pi fun _ => sigma)

/-- The mean extension `⟨r⟩(f) = q(f)⁻¹ ∫ ℓ (∑_i u_i · e) exp (φ ∑_i u_i · e) dσ^{⊗n}` along the
force. -/
noncomputable def meanExtension (n : ℕ) (kB T ℓ : ℝ) (e : EuclideanSpace ℝ (Fin 3)) (f : ℝ) : ℝ :=
  (partitionFunction n kB T ℓ e f)⁻¹ *
    ∫ u : Fin n → Sphere, ℓ * (∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫) *
      Real.exp (f * ℓ / (kB * T) * ∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫)
      ∂(Measure.pi fun _ => sigma)

private lemma partitionFunction_eq (n : ℕ) (kB T ℓ : ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (f : ℝ) :
    partitionFunction n kB T ℓ e f = (4 * Real.pi * sinhc (f * ℓ / (kB * T))) ^ n := by
  let : IsFiniteMeasure sigma := by unfold sigma; infer_instance
  unfold partitionFunction
  simp_rw [Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun u : Sphere =>
    Real.exp (f * ℓ / (kB * T) * ⟪(u : EuclideanSpace ℝ (Fin 3)), e⟫)),
    Fintype.card_fin, integral_exp_inner e he]

private lemma sinhc_pos (φ : ℝ) : 0 < sinhc φ := by
  by_cases hφ : φ = 0
  · simp [sinhc, hφ]
  · rw [sinhc, ite_eq_right hφ]
    rcases lt_or_gt_of_ne hφ with h | h
    · exact div_pos_of_neg_of_neg (by simpa using Real.sinh_lt_sinh.mpr h) h
    · exact div_pos (Real.sinh_pos_iff.mpr h) h

private lemma sinhc_neg (φ : ℝ) : sinhc (-φ) = sinhc φ := by
  simp [sinhc, Real.sinh_neg]

private lemma partitionFunction_pos (n : ℕ) (kB T ℓ : ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (f : ℝ) :
    0 < partitionFunction n kB T ℓ e f := by
  rw [partitionFunction_eq n kB T ℓ e he f]
  exact pow_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sinhc_pos _)) _

private lemma partitionFunction_even (n : ℕ) (kB T ℓ : ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (f : ℝ) :
    partitionFunction n kB T ℓ e (-f) = partitionFunction n kB T ℓ e f := by
  rw [partitionFunction_eq n kB T ℓ e he, partitionFunction_eq n kB T ℓ e he]
  simp only [neg_mul, neg_div, sinhc_neg]

private lemma integrable_weight (n : ℕ) (e : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Integrable (fun u : Fin n → Sphere =>
      Real.exp (t * ∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫))
      (Measure.pi fun _ => sigma) := by
  let : IsFiniteMeasure sigma := by unfold sigma; infer_instance
  let : CompactSpace Sphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hc : Continuous (fun u : Fin n → Sphere =>
      Real.exp (t * ∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫)) := by fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma partitionFunction_hasDerivAt (n : ℕ) (kB T ℓ : ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (f : ℝ) :
    HasDerivAt (partitionFunction n kB T ℓ e)
      ((∫ u : Fin n → Sphere, ℓ * (∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫) *
        Real.exp (f * ℓ / (kB * T) * ∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫)
        ∂(Measure.pi fun _ => sigma)) / (kB * T)) f := by
  let X : (Fin n → Sphere) → ℝ := fun u =>
    (ℓ / (kB * T)) * ∑ i, ⟪(u i : EuclideanSpace ℝ (Fin 3)), e⟫
  have hd : ProbabilityTheory.integrableExpSet X (Measure.pi fun _ => sigma) = Set.univ := by
    ext t
    simp only [Set.mem_univ, iff_true, ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq]
    simpa only [X, ← mul_assoc] using integrable_weight n e (t * (ℓ / (kB * T)))
  have hm : f ∈ interior (ProbabilityTheory.integrableExpSet X
      (Measure.pi fun _ => sigma)) := by rw [hd, interior_univ]; trivial
  convert ProbabilityTheory.hasDerivAt_mgf hm using 1
  · ext g
    simp only [partitionFunction, ProbabilityTheory.mgf, X, mul_div_assoc, mul_assoc]
  · rw [← integral_div]
    apply integral_congr_ae
    filter_upwards with u
    dsimp [X]
    simp only [div_eq_mul_inv]
    ring_nf

private lemma log_partitionFunction_hasDerivAt (n : ℕ) (kB T ℓ : ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (f : ℝ) :
    HasDerivAt (fun g => Real.log (partitionFunction n kB T ℓ e g))
      (meanExtension n kB T ℓ e f / (kB * T)) f := by
  convert (partitionFunction_hasDerivAt n kB T ℓ e f).log
    (partitionFunction_pos n kB T ℓ e he f).ne' using 1
  dsimp [meanExtension]
  ring

private lemma log_single_hasDerivAt (φ : ℝ) (hφ : φ ≠ 0) :
    HasDerivAt (fun x => Real.log (4 * Real.pi * sinhc x)) (langevin φ) φ := by
  have hs : Real.sinh φ ≠ 0 := Real.sinh_eq_zero.not.mpr hφ
  have hd : HasDerivAt (fun x => 4 * Real.pi * sinhc x)
      (4 * Real.pi * ((Real.cosh φ * φ - Real.sinh φ) / φ ^ 2)) φ := by
    have hd := (((Real.hasDerivAt_sinh φ).div (hasDerivAt_id φ) hφ).const_mul
      (4 * Real.pi)).congr_of_eventuallyEq (f₁ := fun x => 4 * Real.pi * sinhc x) (by
        filter_upwards [eventually_ne_nhds hφ] with x hx
        simp [sinhc, hx])
    simpa only [id_eq, mul_one] using hd
  convert hd.log (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
    (sinhc_pos φ).ne') using 1
  rw [langevin, ite_eq_right hφ, sinhc, ite_eq_right hφ]
  field_simp

private lemma log_partitionFunction_nonzero (n : ℕ) (kB T ℓ : ℝ)
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (f : ℝ)
    (hf : f * ℓ / (kB * T) ≠ 0) :
    HasDerivAt (fun g => Real.log (partitionFunction n kB T ℓ e g))
      (n * ℓ * langevin (f * ℓ / (kB * T)) / (kB * T)) f := by
  have hd := ((log_single_hasDerivAt (f * ℓ / (kB * T)) hf).comp f
    (((hasDerivAt_id f).mul_const ℓ).div_const (kB * T))).const_mul (n : ℝ)
  convert hd using 1
  · ext g
    rw [partitionFunction_eq n kB T ℓ e he, Real.log_pow]
    rfl
  · ring

private lemma meanExtension_zero (n : ℕ) (kB T ℓ : ℝ) (hβ : kB * T ≠ 0)
    (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    meanExtension n kB T ℓ e 0 = 0 := by
  have hd := log_partitionFunction_hasDerivAt n kB T ℓ e he 0
  have hdneg : HasDerivAt (fun g => Real.log (partitionFunction n kB T ℓ e g))
      (meanExtension n kB T ℓ e 0 / (kB * T)) (-(0 : ℝ)) := by
    simpa only [neg_zero] using hd
  have hn : HasDerivAt (fun g => Real.log (partitionFunction n kB T ℓ e (-g)))
      (-(meanExtension n kB T ℓ e 0 / (kB * T))) 0 := by
    simpa only [Function.comp_def, neg_zero, mul_neg_one] using
      hdneg.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hn' : HasDerivAt (fun g => Real.log (partitionFunction n kB T ℓ e g))
      (-(meanExtension n kB T ℓ e 0 / (kB * T))) 0 := by
    apply hn.congr_of_eventuallyEq
    filter_upwards with g
    rw [partitionFunction_even n kB T ℓ e he g]
  have hz : meanExtension n kB T ℓ e 0 / (kB * T) = 0 := by
    linarith [hd.unique hn']
  exact (div_eq_zero_iff.mp hz).resolve_right hβ

/-- **Partition function and Langevin force–extension law** (Tokmakoff, Section 9.3). Let
`k_B > 0`, `T > 0`, `ℓ > 0`, `n : ℕ`, `f` real and `e` a unit vector in `ℝ³`, and put
`φ = f ℓ / (k_B T)`. Then `q(f) = (4π S(φ))^n`; `⟨r⟩(f) = k_B T ∂_f ln q(f)` (the function
`f ↦ ln q(f)` has derivative `⟨r⟩(f) / (k_B T)` at `f`); and `⟨r⟩(f) = n ℓ L(φ)`. The first
clause corrects the cited section, which prints `q_conf(f) = 2π sinh φ / φ` and
`q ≈ ∫ dr³ exp(∑_i (fℓ/k_B T) cos θ_i) = (∫_0^{2π} ∫_0^π exp[φ cos θ] sin θ dθ dϕ)^n`
`= (2π sinh(φ)/φ)^n`: the integral it displays equals `(4π sinh φ / φ)^n`, since the
`θ`-integral is `2 sinh φ / φ`. The factor does not change `⟨r⟩(f)`.

Source: Kuhn and Grün (1942); Tokmakoff, Section 9.3. -/
public theorem partitionFunction_and_meanExtension (n : ℕ) (kB T ℓ : ℝ) (hkB : 0 < kB)
    (hT : 0 < T) (hℓ : 0 < ℓ) (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) (f : ℝ) :
    partitionFunction n kB T ℓ e f = (4 * Real.pi * sinhc (f * ℓ / (kB * T))) ^ n ∧
      HasDerivAt (fun g => Real.log (partitionFunction n kB T ℓ e g))
        (meanExtension n kB T ℓ e f / (kB * T)) f ∧
      meanExtension n kB T ℓ e f = n * ℓ * langevin (f * ℓ / (kB * T))
    := by
  have hβ : kB * T ≠ 0 := (mul_pos hkB hT).ne'
  have hd := log_partitionFunction_hasDerivAt n kB T ℓ e he f
  refine ⟨partitionFunction_eq n kB T ℓ e he f, hd, ?_⟩
  by_cases hf : f = 0
  · subst f
    simp [meanExtension_zero n kB T ℓ hβ e he, langevin]
  · have hφ : f * ℓ / (kB * T) ≠ 0 := div_ne_zero (mul_ne_zero hf hℓ.ne') hβ
    have h := hd.unique (log_partitionFunction_nonzero n kB T ℓ e he f hφ)
    exact (div_left_inj₀ hβ).mp h

end WantedExt.Biology.Biophysics.FreelyJointedChainWanted
