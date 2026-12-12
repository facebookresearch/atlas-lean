/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalChemotherapy
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The sensitivity equations of nonlocal chemotherapy

Equation (35) of Bouhamidi–El Harraki–Melouani linearizes the actual forward system around an
infusion and its state. There is a response equation for each bounded direction. Difference
quotients of admissible states, in contrast, require an admissible perturbation from the base
infusion, which may be on the boundary of the box.

## Reference

* A. Bouhamidi, I. El Harraki and Y. Melouani, *Optimal Control of Medical Drug in a Nonlocal
  Model of Solid Tumor Growth*, arXiv:2503.09208v1, §4.1, Lemmas 4.1–4.2 and Eq. (35).
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.NonlocalChemotherapy

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
open MathlibExt.Analysis.PDE.CylinderSobolev (IsCylinderTestFunction)

variable {N : ℕ}

namespace Model

variable (M : Model N)

/-- The coefficients needed for the sensitivity equations: bounded `C¹` nonlinearities and
the derivative-integrability bounds `(A10′)` already used by the model. The adjoint-only
conditions on `K` and `V` are not required. -/
def SensitivityAssumptions : Prop :=
  (IsCb 1 M.F ∧ IsCb 1 (Function.uncurry M.C) ∧ IsCb 1 (Function.uncurry M.Γ)) ∧
    ∃ L : ℝ, ∀ a b,
      |deriv (fun a ↦ M.Γ a b) a| ≤ L * |b| ∧ |deriv (fun a ↦ M.C a b) a| ≤ L * |b|

/-- The sensitivity coefficients satisfy the needed hypotheses under the existing optimality
assumptions, without using the last two, adjoint-specific conditions. -/
theorem SensitivityAssumptions.of_optimalityAssumptions {M : Model N}
    (h : M.OptimalityAssumptions) : M.SensitivityAssumptions :=
  ⟨h.1, h.2.1⟩

/-- The transport flux in (35a), including the variation of the velocity through the nonlocal
field: `V(w_p) ξ + p V'(w_p) w_ξ`. -/
noncomputable def sensitivityFlux (p ξ : Space N → ℝ) (x : Space N) : Space N :=
  ξ x • M.transportVelocity p x + p x • (M.nonlocalField ξ x • deriv M.V (M.nonlocalField p x))

/-- The right side of (35a): density growth, density-dependent killing, and
concentration-dependent killing. The first argument of `C` is concentration. -/
noncomputable def sensitivityReaction (p d ξ η : ℝ) : ℝ :=
  (deriv M.F p - deriv (M.C d) p) * ξ - deriv (fun a ↦ M.C a p) d * η

/-- The right side of (35b): the response of the supply to infusion and concentration,
respectively. The first argument of `Γ` is infusion. -/
noncomputable def sensitivitySupply (I d h η : ℝ) : ℝ :=
  deriv (fun a ↦ M.Γ a d) I * h + deriv (M.Γ I) d * η

private theorem hasDerivAt_affine (a b : ℝ) :
    HasDerivAt (fun e : ℝ ↦ a + e * b) b 0 := by
  have hb : HasDerivAt (fun e : ℝ ↦ e * b) b 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const b
  exact HasDerivAt.const_add a hb

/-- The actual nonlinear transport flux along `p + ε ξ` has derivative `sensitivityFlux`
at zero. The kernel term comes from `nonlocalField_add_smul`, not a frozen velocity. -/
theorem hasDerivAt_transportFlux {p ξ : Space N → ℝ} {x : Space N}
    (hp : IntegrableOn (fun y ↦ M.K x y * p y) M.Ω)
    (hξ : IntegrableOn (fun y ↦ M.K x y * ξ y) M.Ω)
    (hV : DifferentiableAt ℝ M.V (M.nonlocalField p x)) :
    HasDerivAt (fun e : ℝ ↦ (p + e • ξ) x • M.transportVelocity (p + e • ξ) x)
      (M.sensitivityFlux p ξ x) 0 := by
  have hW := hasDerivAt_affine (M.nonlocalField p x) (M.nonlocalField ξ x)
  have hv : HasDerivAt (fun e : ℝ ↦ M.V (M.nonlocalField p x + e * M.nonlocalField ξ x))
      (M.nonlocalField ξ x • deriv M.V (M.nonlocalField p x)) 0 := by
    apply hV.hasDerivAt.scomp_of_eq 0 hW
    simp
  have hh := (hasDerivAt_affine (p x) (ξ x)).smul hv
  change HasDerivAt (fun e : ℝ ↦ (p x + e * ξ x) •
    M.V (M.nonlocalField p x + e * M.nonlocalField ξ x)) _ 0 at hh
  simp only [sensitivityFlux, transportVelocity, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    M.nonlocalField_add_smul _ hp hξ]
  simpa only [zero_mul, add_zero, zero_add, add_comm] using hh

/-- A direction with some positive feasible step. This need not hold for each bounded direction
at a base control on the boundary of the box. -/
def FeasibleRightDirection (I h : ℝ → ℝ) : Prop :=
  ∃ e : ℝ, 0 < e ∧ I + e • h ∈ M.admissibleControls

/-- Convexity of the box makes all shorter nonnegative steps feasible if one positive step
is feasible. This is a real interval of steps, not an empty limit set. -/
theorem admissible_on_segment {I h : ℝ → ℝ} {e₀ : ℝ} (hI : I ∈ M.admissibleControls)
    (he₀ : 0 < e₀) (hstep : I + e₀ • h ∈ M.admissibleControls)
    {e : ℝ} (he : e ∈ Icc 0 e₀) : I + e • h ∈ M.admissibleControls := by
  have hq : 0 ≤ e / e₀ := div_nonneg he.1 he₀.le
  have hq1 : e / e₀ ≤ 1 := (div_le_one he₀).2 he.2
  have hc := M.convex_admissibleControls hI hstep (sub_nonneg.mpr hq1) hq
    (show 1 - e / e₀ + e / e₀ = 1 by ring)
  have hEq : (1 - e / e₀) • I + (e / e₀) • (I + e₀ • h) = I + e • h := by
    funext t
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [he₀.ne']; ring
  rwa [hEq] at hc

/-- Existence of a positive feasible step is equivalent to feasibility eventually as the step
size tends to zero from the right, for an admissible base infusion. -/
theorem feasibleRightDirection_iff_eventually {I h : ℝ → ℝ} (hI : I ∈ M.admissibleControls) :
    M.FeasibleRightDirection I h ↔ ∀ᶠ e in 𝓝[>] (0 : ℝ), I + e • h ∈ M.admissibleControls := by
  constructor
  · rintro ⟨e₀, h₀, he₀⟩
    filter_upwards [Ioo_mem_nhdsGT h₀] with e he
    exact M.admissible_on_segment hI h₀ he₀ ⟨he.1.le, he.2.le⟩
  · intro hh
    obtain ⟨e, h⟩ := (hh.and self_mem_nhdsWithin).exists
    exact ⟨e, h.2, h.1⟩

end Model

/-- A negative constant direction at zero infusion cannot take any positive step when the
treatment horizon is positive. -/
theorem Model.not_feasibleRightDirection_neg_one_at_zero (M : Model N) (hT : 0 < M.T) :
    ¬ M.FeasibleRightDirection 0 (fun _ ↦ -1) := by
  rintro ⟨e, he, hstep⟩
  have hbad : ∀ᵐ _ : ℝ ∂volume.restrict (Ioc 0 M.T), False := by
    filter_upwards [hstep.2] with t ht
    have hnonneg : 0 ≤ -e := by simpa using ht.1
    exact (not_le_of_gt he) (nonpos_of_neg_nonneg hnonneg)
  have hz : (volume.restrict (Ioc 0 M.T)) univ = 0 := by
    simpa only [not_false_eq_true, Set.ofPred_true] using (ae_iff.mp hbad)
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_eq_zero] at hz
  exact hT.not_ge hz

/-- An `H¹(ℝᴺ)` function with the actual weak gradient used in the model. Both terms in the
norm belong to `L²`; in particular the default `weakGradient` value for missing witnesses
cannot give membership. -/
def HasSensitivityH1 (u : Space N → ℝ) : Prop :=
  MemLp u 2 ∧ MemLp (weakGradient u) 2 ∧ IsWeakGradient u (weakGradient u)

open scoped Classical in
/-- The equivalent sum norm of `H¹` on `HasSensitivityH1`, and `⊤` otherwise. Unlike `toReal` on an
infinite norm, this cannot turn a missing gradient or nonintegrable function into zero. -/
noncomputable def sensitivityH1Norm (u : Space N → ℝ) : ℝ≥0∞ :=
  if HasSensitivityH1 u then eLpNorm u 2 volume + eLpNorm (weakGradient u) 2 volume else ⊤

private theorem weakGradient_zero_ae : weakGradient (0 : Space N → ℝ) =ᵐ[volume] 0 := by
  have h : IsWeakGradient (0 : Space N → ℝ) 0 := by
    intro ψ hψ hs
    simp
  exact weakGradient_ae_eq h locallyIntegrable_zero

/-- Zero has genuine `H¹` membership, with its weak gradient also zero almost everywhere. -/
theorem hasSensitivityH1_zero : HasSensitivityH1 (0 : Space N → ℝ) := by
  have hm : MemLp (0 : Space N → Space N) 2 (volume : Measure (Space N)) := by simp
  refine ⟨by simp, (memLp_congr_ae weakGradient_zero_ae).2 hm, ?_⟩
  intro ψ hψ hs
  have h : (fun x ↦ ψ x • weakGradient (0 : Space N → ℝ) x) =ᵐ[volume] 0 := by
    filter_upwards [weakGradient_zero_ae (N := N)] with x hx
    simp [hx]
  rw [integral_congr_ae h]
  simp

/-- The sensitivity norm of zero is zero. -/
@[simp] theorem sensitivityH1Norm_zero : sensitivityH1Norm (0 : Space N → ℝ) = 0 := by
  classical
  rw [sensitivityH1Norm, ite_eq_left hasSensitivityH1_zero,
    eLpNorm_congr_ae weakGradient_zero_ae]
  simp

/-- A tested sensitivity residual is integrable in space almost everywhere in time, with
integrable spatial integral in time, and has zero space-time integral. -/
def VanishingWeakResidual (T : ℝ) (f : ℝ → Space N → ℝ) : Prop :=
  (∀ᵐ t ∂volume.restrict (Ioc 0 T), Integrable (f t)) ∧
    IntegrableOn (fun t ↦ ∫ x, f t x) (Ioc 0 T) ∧ (∫ t in Ioc 0 T, ∫ x, f t x) = 0

/-- The weak sensitivity system (35) at the actual model state `(p,d)` for infusion `I` and
bounded direction `h`. The response `(ξ,η)` is in `C([0,T];L¹(ℝᴺ)) × C([0,T];H¹(ℝᴺ))`, with
zero initial traces. The transport equation uses `sensitivityFlux`; diffusion uses the actual
weak gradient of `η`. All tested residuals are integrable, so their vanishing cannot be a junk
value of integration. -/
structure Model.IsSensitivityState (M : Model N) (I : ℝ → ℝ) (p d : ℝ → Space N → ℝ)
    (h : ℝ → ℝ) (ξ η : ℝ → Space N → ℝ) : Prop where
  density_mem : ∀ t ∈ Icc 0 M.T, Integrable (ξ t)
  drug_mem : ∀ t ∈ Icc 0 M.T, HasSensitivityH1 (η t)
  density_continuous : ∀ t ∈ Icc 0 M.T,
    Tendsto (fun s ↦ eLpNorm (ξ s - ξ t) 1 volume) (𝓝[Icc 0 M.T] t) (𝓝 0)
  drug_continuous : ∀ t ∈ Icc 0 M.T,
    Tendsto (fun s ↦ sensitivityH1Norm (η s - η t)) (𝓝[Icc 0 M.T] t) (𝓝 0)
  initial_density : ξ 0 =ᵐ[volume] 0
  initial_drug : η 0 =ᵐ[volume] 0
  density_equation : ∀ ψ : ℝ → Space N → ℝ, IsCylinderTestFunction M.T univ ψ →
    VanishingWeakResidual M.T fun t x ↦ ξ t x * deriv (fun s ↦ ψ s x) t +
      ⟪M.sensitivityFlux (p t) (ξ t) x, gradient (ψ t) x⟫ +
      M.sensitivityReaction (p t x) (d t x) (ξ t x) (η t x) * ψ t x
  drug_equation : ∀ ψ : ℝ → Space N → ℝ, IsCylinderTestFunction M.T univ ψ →
    VanishingWeakResidual M.T fun t x ↦ η t x * deriv (fun s ↦ ψ s x) t -
      M.D x * ⟪weakGradient (η t) x, gradient (ψ t) x⟫ +
      M.sensitivitySupply (I t) (d t x) (h t) (η t x) * ψ t x

private theorem vanishingWeakResidual_of_ae_zero {T : ℝ} {f : ℝ → Space N → ℝ}
    (hf : ∀ t, f t =ᵐ[volume] 0) : VanishingWeakResidual T f := by
  have h (t : ℝ) : (∫ x, f t x) = 0 := by rw [integral_congr_ae (hf t)]; simp
  have hz : Integrable (0 : Space N → ℝ) := by simp
  refine ⟨ae_of_all _ (fun t ↦ hz.congr (hf t).symm), ?_, ?_⟩
  · simp_rw [h]
    exact (integrable_zero ℝ ℝ volume).integrableOn
  · simp [h]

/-- Zero direction admits the genuine zero response, including the equation integrability
requirements and both initial traces. -/
theorem Model.isSensitivityState_zero (M : Model N) (I : ℝ → ℝ) (p d : ℝ → Space N → ℝ) :
    M.IsSensitivityState I p d 0 0 0 := by
  refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ hasSensitivityH1_zero, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simpa using (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := 𝓝[Icc 0 M.T] t))
  · intro t ht
    simpa using (tendsto_const_nhds (x := (0 : ℝ≥0∞)) (f := 𝓝[Icc 0 M.T] t))
  · exact EventuallyEq.rfl
  · exact EventuallyEq.rfl
  · intro ψ _
    refine vanishingWeakResidual_of_ae_zero fun t ↦ ae_of_all _ fun x ↦ ?_
    simp [Model.sensitivityFlux, Model.nonlocalField, Model.sensitivityReaction]
  · intro ψ _
    refine vanishingWeakResidual_of_ae_zero fun t ↦ ?_
    filter_upwards [weakGradient_zero_ae (N := N)] with x hx
    simp [Model.sensitivitySupply, hx]

/-- Uniform right difference-quotient convergence of actual perturbed states to the sensitivity
response, in the space-time norms of Lemma 4.2. This is used only for feasible right directions. -/
def Model.SensitivityQuotients (M : Model N) (I : ℝ → ℝ) (p d : ℝ → Space N → ℝ)
    (h : ℝ → ℝ) (ξ η : ℝ → Space N → ℝ) : Prop :=
  ∀ pε dε : ℝ → ℝ → Space N → ℝ,
    (∀ᶠ e in 𝓝[>] (0 : ℝ), M.IsState (I + e • h) (pε e) (dε e)) →
    ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 M.T,
      eLpNorm (fun x ↦ (pε e t x - p t x) / e - ξ t x) 1 volume ≤ δ ∧
        sensitivityH1Norm (fun x ↦ (dε e t x - d t x) / e - η t x) ≤ δ

end Domains.Biology.CancerGenomics.NonlocalChemotherapy
