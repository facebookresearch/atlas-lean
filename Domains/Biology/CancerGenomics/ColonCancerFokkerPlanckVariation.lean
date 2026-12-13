/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# First variations for colon cancer Fokker–Planck control

This module derives variations of the actual forward equation (Roy–Pal, (3.7)–(3.10)) and
tracking cost (3.11), [arXiv:2209.03812v1](https://arxiv.org/abs/2209.03812v1). The Lagrangian
is the cost plus the forward residual tested against a multiplier `p` with terminal value zero.
The initial density is fixed. Spatial tests need not vanish on the boundary: the forward
flux is zero there, and the natural adjoint boundary term is the conormal flux of the
adjoint diffusion. In particular no equality of the four diffusivities is assumed.

The derivative here is of the scalar function obtained by varying density and dose along a
line with a fixed multiplier. It does not assert existence of an adjoint, differentiability of
the control-to-state map, or the optimal-control variational inequality. The formulas are derived
from the forward equation and the cost, not copied from the printed (ADJ) and (OPT): the density
is absent from adjoint advection and present in the dose gradient, which uses both cost weights.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck

open MeasureTheory Set Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder IsWeakDerivOn MemCSobolev)
open scoped BigOperators ContDiff

set_option autoImplicit false

/-- The part of the actual four-coordinate drift that is linear in the dose direction `V`,
that is, `B₀(x) V₀ + B₁(x) V₁`. The component vectors are given by `drift_sub_drift_zero`. -/
noncomputable def doseDrift (P : Params) (x : E 4) (V : Fin 2 → ℝ) : E 4 :=
  drift P x V - drift P x 0

/-- An affine change of dose changes the model drift by the scaled dose drift. -/
theorem drift_add_smul (P : Params) (x : E 4) (U V : Fin 2 → ℝ) (ε : ℝ) :
    drift P x (U + ε • V) = drift P x U + ε • doseDrift P x V := by
  unfold doseDrift
  ext j
  fin_cases j <;> simp [drift] <;> ring

/-- The no-flux diffusion/advection pairing at a point of space-time. `Df` is the spatial
gradient of the density `f` and `p` is the multiplier. The diagonal diffusion in coordinate `j`
is `σ j ^ 2 / 2`, as in the canonical forward weak equation. -/
noncomputable def fluxPairing (P : Params) (σ : Fin 4 → ℝ) (U : ℝ → Fin 2 → ℝ)
    (f : ℝ → E 4 → ℝ) (Df : Fin 4 → ℝ → E 4 → ℝ) (p : ℝ → E 4 → ℝ)
    (t : ℝ) (x : E 4) : ℝ :=
  ∑ j, (σ j ^ 2 / 2 * Df j t x - drift P x (U t) j * f t x) * partialDeriv j (p t) x

/-- Space-time integrand of the tested forward residual: move the time derivative of `f`
onto `p` and use `fluxPairing` for the spatial terms. -/
noncomputable def residualIntegrand (P : Params) (σ : Fin 4 → ℝ) (U : ℝ → Fin 2 → ℝ)
    (f : ℝ → E 4 → ℝ) (Df : Fin 4 → ℝ → E 4 → ℝ) (p : ℝ → E 4 → ℝ)
    (t : ℝ) (x : E 4) : ℝ :=
  -(f t x * deriv (fun s => p s x) t) + fluxPairing P σ U f Df p t x

/-- The change of the residual integrand in the dose slot at a fixed density `f`.
The density multiplies the directional drift, with a minus sign from the forward flux. -/
noncomputable def doseResidualIntegrand (P : Params) (V : ℝ → Fin 2 → ℝ)
    (f p : ℝ → E 4 → ℝ) (t : ℝ) (x : E 4) : ℝ :=
  -(f t x * ∑ j, doseDrift P x (V t) j * partialDeriv j (p t) x)

/-- Forward residual with a fixed initial density, for a multiplier with terminal value zero.
The weak form uses no boundary value restriction on the multiplier in space. -/
noncomputable def weakResidual (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf : ℝ)
    (f₀ : E 4 → ℝ) (f : ℝ → E 4 → ℝ) (Df : Fin 4 → ℝ → E 4 → ℝ)
    (U : ℝ → Fin 2 → ℝ) (p : ℝ → E 4 → ℝ) : ℝ :=
  (∫ z in cylinder Tf Ω, residualIntegrand P σ U f Df p z.1 z.2) - ∫ x in Ω, f₀ x * p 0 x

/-- The quadratic expansion of the actual forward residual integrand under simultaneous density
and dose changes. `Dg` is the gradient of `g`; the perturbed gradient is `Df + ε Dg`. -/
theorem residualIntegrand_add_smul (P : Params) (σ : Fin 4 → ℝ) (U V : ℝ → Fin 2 → ℝ)
    (f g p : ℝ → E 4 → ℝ) (Df Dg : Fin 4 → ℝ → E 4 → ℝ) (ε t : ℝ) (x : E 4) :
    residualIntegrand P σ (U + ε • V) (f + ε • g) (Df + ε • Dg) p t x =
      residualIntegrand P σ U f Df p t x +
        ε * (residualIntegrand P σ U g Dg p t x + doseResidualIntegrand P V f p t x) +
        ε ^ 2 * doseResidualIntegrand P V g p t x := by
  have hflux : fluxPairing P σ (U + ε • V) (f + ε • g) (Df + ε • Dg) p t x =
      ∑ j, ((σ j ^ 2 / 2 * Df j t x - drift P x (U t) j * f t x) *
          partialDeriv j (p t) x +
        ε * ((σ j ^ 2 / 2 * Dg j t x - drift P x (U t) j * g t x -
          doseDrift P x (V t) j * f t x) * partialDeriv j (p t) x) +
        ε ^ 2 * (-(doseDrift P x (V t) j * g t x * partialDeriv j (p t) x))) := by
    unfold fluxPairing
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, drift_add_smul,
      PiLp.add_apply, PiLp.smul_apply]
    ring
  have hmid :
      (∑ j, (σ j ^ 2 / 2 * Dg j t x - drift P x (U t) j * g t x -
        doseDrift P x (V t) j * f t x) * partialDeriv j (p t) x) =
      fluxPairing P σ U g Dg p t x + doseResidualIntegrand P V f p t x := by
    unfold fluxPairing doseResidualIntegrand
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hquad : (∑ j, -(doseDrift P x (V t) j * g t x * partialDeriv j (p t) x)) =
      doseResidualIntegrand P V g p t x := by
    unfold doseResidualIntegrand
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold residualIntegrand
  rw [hflux, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hmid, hquad]
  simp only [fluxPairing, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Integrability of the four components needed for the tested residual expansion. These are
conditions on explicit products of state, directions, actual model drift and multiplier;
they do not assert an equation or any derivative formula. -/
structure ResidualIntegrable (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf : ℝ)
    (U V : ℝ → Fin 2 → ℝ) (f g p : ℝ → E 4 → ℝ) (Df Dg : Fin 4 → ℝ → E 4 → ℝ) : Prop where
  /-- Integrability of the residual at the state and dose. -/
  base : IntegrableOn (Function.uncurry (residualIntegrand P σ U f Df p)) (cylinder Tf Ω)
  /-- Integrability in the density direction at fixed dose. -/
  state : IntegrableOn (Function.uncurry (residualIntegrand P σ U g Dg p)) (cylinder Tf Ω)
  /-- Integrability in the dose direction at fixed density. -/
  dose : IntegrableOn (Function.uncurry (doseResidualIntegrand P V f p)) (cylinder Tf Ω)
  /-- Integrability of the product of density and dose changes. -/
  mixed : IntegrableOn (Function.uncurry (doseResidualIntegrand P V g p)) (cylinder Tf Ω)

private theorem integral_quadratic {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) (hc : Integrable c μ) (ε : ℝ) :
    (∫ x, (a x + ε * b x + ε ^ 2 * c x) ∂μ) =
      (∫ x, a x ∂μ) + ε * (∫ x, b x ∂μ) + ε ^ 2 * (∫ x, c x ∂μ) := by
  have hab : Integrable (fun x => a x + ε * b x) μ := ha.add (hb.const_mul ε)
  rw [integral_add hab (hc.const_mul (ε ^ 2)),
    integral_add ha (hb.const_mul ε), integral_const_mul, integral_const_mul]

/-- Exact polynomial expansion of the weak residual, with unchanged initial density and test.
The linear coefficient is the state-direction residual integrand plus the dose-direction pairing;
the quadratic coefficient is solely the mixed advection term. -/
theorem weakResidual_add_smul (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf : ℝ)
    (f₀ : E 4 → ℝ) (U V : ℝ → Fin 2 → ℝ) (f g p : ℝ → E 4 → ℝ)
    (Df Dg : Fin 4 → ℝ → E 4 → ℝ) (h : ResidualIntegrable P σ Ω Tf U V f g p Df Dg) (ε : ℝ) :
    weakResidual P σ Ω Tf f₀ (f + ε • g) (Df + ε • Dg) (U + ε • V) p =
      weakResidual P σ Ω Tf f₀ f Df U p +
        ε * ((∫ z in cylinder Tf Ω, residualIntegrand P σ U g Dg p z.1 z.2) +
          ∫ z in cylinder Tf Ω, doseResidualIntegrand P V f p z.1 z.2) +
        ε ^ 2 * (∫ z in cylinder Tf Ω, doseResidualIntegrand P V g p z.1 z.2) := by
  simp only [weakResidual, residualIntegrand_add_smul]
  have hsum : IntegrableOn (fun z : ℝ × E 4 => residualIntegrand P σ U g Dg p z.1 z.2 +
      doseResidualIntegrand P V f p z.1 z.2) (cylinder Tf Ω) := h.state.add h.dose
  have he := integral_quadratic h.base hsum h.mixed ε
  have hs := integral_add h.state h.dose
  simp only [Function.uncurry] at he hs
  rw [he, hs]
  ring

private theorem integral_sq_add_smul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b : X → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) (ε : ℝ) :
    (∫ x, (a x + ε * b x) ^ 2 ∂μ) = (∫ x, a x ^ 2 ∂μ) +
      ε * (2 * ∫ x, a x * b x ∂μ) + ε ^ 2 * (∫ x, b x ^ 2 ∂μ) := by
  have hab : Integrable (fun x => a x * b x) μ := by
    convert ((((ha.add hb).integrable_sq.sub ha.integrable_sq).sub hb.integrable_sq).const_mul
      (1 / 2 : ℝ)) using 1
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hpoint (x : X) : (a x + ε * b x) ^ 2 =
      a x ^ 2 + ε * (2 * (a x * b x)) + ε ^ 2 * b x ^ 2 := by ring
  simp_rw [hpoint]
  rw [integral_quadratic ha.integrable_sq (hab.const_mul 2) hb.integrable_sq, integral_const_mul]

/-- Linear coefficient of the tracking cost when density varies by `g` and dose varies by `V`.
The two dose components carry the separate cost weights `ν₁`, `ν₂`. -/
noncomputable def trackingVariation (Ω : Set (E 4)) (Tf α ν₁ ν₂ : ℝ)
    (fstar f g : ℝ → E 4 → ℝ) (U V : ℝ → Fin 2 → ℝ) : ℝ :=
  α * (∫ z in cylinder Tf Ω, (f z.1 z.2 - fstar z.1 z.2) * g z.1 z.2) +
    ν₁ * (∫ t in Ioo 0 Tf, U t 0 * V t 0) + ν₂ * (∫ t in Ioo 0 Tf, U t 1 * V t 1)

/-- Exact quadratic expansion of the actual tracking cost along a joint density and dose line
under the square-integrability hypotheses on the tracking error, base dose and directions. -/
theorem cost_add_smul (Ω : Set (E 4)) (Tf α ν₁ ν₂ : ℝ) (fstar f g : ℝ → E 4 → ℝ)
    (U V : ℝ → Fin 2 → ℝ)
    (hf : MemLp (Function.uncurry (f - fstar)) 2 (volume.restrict (cylinder Tf Ω)))
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder Tf Ω)))
    (hU : ∀ i, MemLp (fun t => U t i) 2 (volume.restrict (Ioo 0 Tf)))
    (hV : ∀ i, MemLp (fun t => V t i) 2 (volume.restrict (Ioo 0 Tf))) (ε : ℝ) :
    cost Ω Tf α ν₁ ν₂ fstar (f + ε • g) (U + ε • V) = cost Ω Tf α ν₁ ν₂ fstar f U +
      ε * trackingVariation Ω Tf α ν₁ ν₂ fstar f g U V + ε ^ 2 * cost Ω Tf α ν₁ ν₂ 0 g V := by
  have hstate (z : ℝ × E 4) : f z.1 z.2 + ε * g z.1 z.2 - fstar z.1 z.2 =
      (f z.1 z.2 - fstar z.1 z.2) + ε * g z.1 z.2 := by ring
  simp only [cost, trackingVariation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, sub_zero, hstate]
  have hf' : MemLp (fun z : ℝ × E 4 => f z.1 z.2 - fstar z.1 z.2) 2
      (volume.restrict (cylinder Tf Ω)) := hf
  have he := integral_sq_add_smul hf' hg ε
  simp only [Function.uncurry] at he
  rw [he, integral_sq_add_smul (hU 0) (hV 0), integral_sq_add_smul (hU 1) (hV 1)]
  ring

/-- The Lagrangian for a fixed forward test multiplier and a fixed initial density, in the sign
convention `J + R`, where `R` is `weakResidual`. -/
noncomputable def lagrangian (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf α ν₁ ν₂ : ℝ)
    (f₀ : E 4 → ℝ) (fstar f : ℝ → E 4 → ℝ) (Df : Fin 4 → ℝ → E 4 → ℝ)
    (U : ℝ → Fin 2 → ℝ) (p : ℝ → E 4 → ℝ) : ℝ :=
  cost Ω Tf α ν₁ ν₂ fstar f U + weakResidual P σ Ω Tf f₀ f Df U p

/-- The exact first variation of the actual cost plus the tested forward residual along
`ε ↦ (f + ε g, Df + ε Dg, U + ε V)`, at zero with `p` and `f₀` fixed. The state term pairs
`g` with adjoint advection *without* a density multiplier. The dose term comes from
`doseResidualIntegrand` and *does* carry the density. This is a scalar line derivative,
not a derivative of the control-to-state map. -/
theorem hasDerivAt_lagrangianLine (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf α ν₁ ν₂ : ℝ)
    (f₀ : E 4 → ℝ) (fstar f g p : ℝ → E 4 → ℝ) (Df Dg : Fin 4 → ℝ → E 4 → ℝ)
    (U V : ℝ → Fin 2 → ℝ)
    (hf : MemLp (Function.uncurry (f - fstar)) 2 (volume.restrict (cylinder Tf Ω)))
    (hg : MemLp (Function.uncurry g) 2 (volume.restrict (cylinder Tf Ω)))
    (hU : ∀ i, MemLp (fun t => U t i) 2 (volume.restrict (Ioo 0 Tf)))
    (hV : ∀ i, MemLp (fun t => V t i) 2 (volume.restrict (Ioo 0 Tf)))
    (hR : ResidualIntegrable P σ Ω Tf U V f g p Df Dg) :
    HasDerivAt (fun ε : ℝ => lagrangian P σ Ω Tf α ν₁ ν₂ f₀ fstar
      (f + ε • g) (Df + ε • Dg) (U + ε • V) p)
      (trackingVariation Ω Tf α ν₁ ν₂ fstar f g U V +
        ((∫ z in cylinder Tf Ω, residualIntegrand P σ U g Dg p z.1 z.2) +
          ∫ z in cylinder Tf Ω, doseResidualIntegrand P V f p z.1 z.2)) 0 := by
  let L := lagrangian P σ Ω Tf α ν₁ ν₂ f₀ fstar f Df U p
  let A := trackingVariation Ω Tf α ν₁ ν₂ fstar f g U V +
    ((∫ z in cylinder Tf Ω, residualIntegrand P σ U g Dg p z.1 z.2) +
      ∫ z in cylinder Tf Ω, doseResidualIntegrand P V f p z.1 z.2)
  let B := cost Ω Tf α ν₁ ν₂ 0 g V + ∫ z in cylinder Tf Ω,
    doseResidualIntegrand P V g p z.1 z.2
  have heq : (fun ε : ℝ => lagrangian P σ Ω Tf α ν₁ ν₂ f₀ fstar
      (f + ε • g) (Df + ε • Dg) (U + ε • V) p) = fun ε => L + ε * A + ε ^ 2 * B := by
    funext ε
    dsimp [L, A, B, lagrangian]
    rw [cost_add_smul Ω Tf α ν₁ ν₂ fstar f g U V hf hg hU hV,
      weakResidual_add_smul P σ Ω Tf f₀ U V f g p Df Dg hR]
    ring
  rw [heq]
  change HasDerivAt (fun ε : ℝ => L + ε * A + ε ^ 2 * B) A 0
  have hlin : HasDerivAt (fun ε : ℝ => L + ε * A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const A).const_add L
  have hquad : HasDerivAt (fun ε : ℝ => ε ^ 2 * B) 0 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const B
  simpa only [add_zero] using hlin.fun_add hquad

/-- The line from one admissible dose to another stays in the model's dose box, with both dose
components square integrable. -/
theorem add_smul_sub_mem_admissibleControls {Tf : ℝ} {D : Fin 2 → ℝ} {U W : ℝ → Fin 2 → ℝ}
    (hU : U ∈ admissibleControls Tf D) (hW : W ∈ admissibleControls Tf D)
    {ε : ℝ} (hε : ε ∈ Icc 0 1) : U + ε • (W - U) ∈ admissibleControls Tf D := by
  refine ⟨fun i => ?_, fun t ht i => ?_⟩
  · exact (hU.1 i).add (((hW.1 i).sub (hU.1 i)).const_smul ε)
  · obtain ⟨hU0, hU1⟩ := hU.2 t ht i
    obtain ⟨hW0, hW1⟩ := hW.2 t ht i
    change 0 ≤ U t i + ε * (W t i - U t i) ∧ U t i + ε * (W t i - U t i) ≤ D i
    have h' : 0 ≤ 1 - ε := sub_nonneg.mpr hε.2
    constructor
    · nlinarith [mul_nonneg h' hU0, mul_nonneg hε.1 hW0]
    · nlinarith [mul_nonneg h' (sub_nonneg.mpr hU1), mul_nonneg hε.1 (sub_nonneg.mpr hW1)]

/-- The forward mass balance against each ambient spatial test, with a specified gradient
witness. This is the balance used by `IsNoFluxWeakSolution`. -/
def HasSpatialBalance (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf : ℝ)
    (f₀ : E 4 → ℝ) (U : ℝ → Fin 2 → ℝ) (f : ℝ → E 4 → ℝ)
    (Df : Fin 4 → ℝ → E 4 → ℝ) : Prop :=
  ∀ ψ : E 4 → ℝ, IsTestFunctionOn univ ψ → ∀ t ∈ Icc 0 Tf,
    (∫ x in Ω, f t x * ψ x) = (∫ x in Ω, f₀ x * ψ x) -
      ∫ s in Ioo 0 t, ∫ x in Ω, fluxPairing P σ U f Df (fun _ => ψ) s x

/-- Every canonical no-flux state has square-integrable weak spatial gradients witnessing
its spatial mass/flux balance. -/
theorem IsStateSolution.exists_spatialBalance {P : Params} {σ : Fin 4 → ℝ}
    {Ω : Set (E 4)} {Tf : ℝ} {f₀ : E 4 → ℝ} {U : ℝ → Fin 2 → ℝ} {f : ℝ → E 4 → ℝ}
    (hf : IsStateSolution P σ Ω Tf U f₀ f) :
    ∃ Df : Fin 4 → ℝ → E 4 → ℝ,
      (∀ j, MemLp (Function.uncurry (Df j)) 2 (volume.restrict (cylinder Tf Ω))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 Tf), ∀ j,
        IsWeakDerivOn Ω (Pi.single j 1) (f t) (Df j t)) ∧
      HasSpatialBalance P σ Ω Tf f₀ U f Df :=
  hf.2.2.2

private theorem integrate_balance {Tf m₀ : ℝ} (hT : 0 ≤ Tf) {m G θ : ℝ → ℝ}
    (hG : IntegrableOn G (Ioo 0 Tf)) (hθ : ContDiff ℝ 1 θ) (hθT : θ Tf = 0)
    (hM : ∀ t ∈ Icc 0 Tf, m t = m₀ - ∫ s in Ioo 0 t, G s) :
    (∫ t in Ioo 0 Tf, (-(deriv θ t * m t) + θ t * G t)) = θ 0 * m₀ := by
  let a (t : ℝ) := m₀ - ∫ s in (0 : ℝ)..t, G s
  have hi : IntervalIntegrable G volume 0 Tf :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).2 hG
  have hac : AbsolutelyContinuousOnInterval a 0 Tf :=
    (contDiff_const (c := m₀) (n := 1)).contDiffOn.absolutelyContinuousOnInterval.fun_sub
      (hi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have hθac : AbsolutelyContinuousOnInterval θ 0 Tf :=
    hθ.contDiffOn.absolutelyContinuousOnInterval
  have had : ∀ᵐ t : ℝ, t ∈ uIcc 0 Tf → deriv a t = -G t := by
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
    exact ((ht hmem 0 left_mem_uIcc).const_sub m₀).deriv
  have hip := hac.integral_deriv_mul_eq_sub hθac
  have hreplace : (∫ t in (0 : ℝ)..Tf, (deriv a t * θ t + a t * deriv θ t)) =
      ∫ t in (0 : ℝ)..Tf, (-G t * θ t + a t * deriv θ t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [had] with t ht hmem
    rw [ht (uIoc_subset_uIcc hmem)]
  rw [hreplace, intervalIntegral.integral_of_le hT, integral_Ioc_eq_integral_Ioo] at hip
  have hm (t : ℝ) (ht : t ∈ Ioo 0 Tf) : m t = a t := by
    change m t = m₀ - ∫ s in (0 : ℝ)..t, G s
    rw [hM t (Ioo_subset_Icc_self ht), intervalIntegral.integral_of_le ht.1.le,
      integral_Ioc_eq_integral_Ioo]
  calc
    (∫ t in Ioo 0 Tf, (-(deriv θ t * m t) + θ t * G t)) =
        -(∫ t in Ioo 0 Tf, (-G t * θ t + a t * deriv θ t)) := by
      rw [← integral_neg]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [hm t ht]
      ring
    _ = θ 0 * m₀ := by rw [hip, hθT]; simp [a, mul_comm]

/-- The time derivative and flux pairing for a product of a smooth time factor and a smooth
spatial test. In particular the spatial derivatives need not have zero boundary trace. -/
theorem residualIntegrand_mul_test (P : Params) (σ : Fin 4 → ℝ) (U : ℝ → Fin 2 → ℝ)
    (f : ℝ → E 4 → ℝ) (Df : Fin 4 → ℝ → E 4 → ℝ) {θ : ℝ → ℝ} {ψ : E 4 → ℝ}
    {t : ℝ} {x : E 4} (hθ : DifferentiableAt ℝ θ t) (hψ : DifferentiableAt ℝ ψ x) :
    residualIntegrand P σ U f Df (fun s y => θ s * ψ y) t x =
      -(deriv θ t * (f t x * ψ x)) + θ t * fluxPairing P σ U f Df (fun _ => ψ) t x := by
  have hp (j : Fin 4) : partialDeriv j (fun y => θ t * ψ y) x =
      θ t * partialDeriv j ψ x := by
    simp [partialDeriv, fderiv_const_mul hψ]
  unfold residualIntegrand fluxPairing
  rw [deriv_mul_const hθ]
  simp_rw [hp, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

/-- The weak residual vanishes for a separated multiplier $\theta(t)\,\psi(x)$ with $\theta$ of
class $C^1$, $\theta(T_f) = 0$ and $0 \le T_f$, provided the unweighted flux and the two
time-weighted products are integrable on the cylinder.
`ψ` is an ambient spatial test, so it may be nonzero on the boundary. This follows from the
canonical no-flux mass/flux balance, via Fubini and temporal integration by parts. -/
theorem weakResidual_mul_test_eq_zero {P : Params} {σ : Fin 4 → ℝ} {Ω : Set (E 4)} {Tf : ℝ}
    {f₀ : E 4 → ℝ} {U : ℝ → Fin 2 → ℝ} {f : ℝ → E 4 → ℝ}
    {Df : Fin 4 → ℝ → E 4 → ℝ} {θ : ℝ → ℝ} {ψ : E 4 → ℝ}
    (hT : 0 ≤ Tf) (hbal : HasSpatialBalance P σ Ω Tf f₀ U f Df)
    (hθ : ContDiff ℝ 1 θ) (hθT : θ Tf = 0) (hψ : IsTestFunctionOn univ ψ)
    (hflux : IntegrableOn (Function.uncurry (fluxPairing P σ U f Df (fun _ => ψ)))
      (cylinder Tf Ω))
    (hm : IntegrableOn (fun z : ℝ × E 4 => -(deriv θ z.1) * (f z.1 z.2 * ψ z.2))
      (cylinder Tf Ω))
    (hg : IntegrableOn (fun z : ℝ × E 4 =>
      θ z.1 * fluxPairing P σ U f Df (fun _ => ψ) z.1 z.2) (cylinder Tf Ω)) :
    weakResidual P σ Ω Tf f₀ f Df U (fun t x => θ t * ψ x) = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 Tf)
  let ν := (volume : Measure (E 4)).restrict Ω
  let a (z : ℝ × E 4) := -(deriv θ z.1) * (f z.1 z.2 * ψ z.2)
  let b (z : ℝ × E 4) := θ z.1 * fluxPairing P σ U f Df (fun _ => ψ) z.1 z.2
  let m (t : ℝ) := ∫ x in Ω, f t x * ψ x
  let G (t : ℝ) := ∫ x in Ω, fluxPairing P σ U f Df (fun _ => ψ) t x
  have hprod : volume.restrict (cylinder Tf Ω) = μ.prod ν := by
    rw [cylinder, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have ha : Integrable a (μ.prod ν) := hprod ▸ hm
  have hb : Integrable b (μ.prod ν) := hprod ▸ hg
  have hG' : Integrable (fun z : ℝ × E 4 => fluxPairing P σ U f Df (fun _ => ψ) z.1 z.2)
      (μ.prod ν) := hprod ▸ hflux
  have hG : IntegrableOn G (Ioo 0 Tf) := hG'.integral_prod_left
  have hsplit : (∫ z in cylinder Tf Ω,
      residualIntegrand P σ U f Df (fun t x => θ t * ψ x) z.1 z.2) =
      (∫ t in Ioo 0 Tf, (-(deriv θ t * m t) + θ t * G t)) := by
    rw [hprod]
    have hpoint (z : ℝ × E 4) : residualIntegrand P σ U f Df
        (fun t x => θ t * ψ x) z.1 z.2 = a z + b z := by
      rw [residualIntegrand_mul_test P σ U f Df
        ((hθ.differentiable (by decide)) z.1) ((hψ.1.differentiable (by simp)) z.2)]
      simp only [a, b, neg_mul]
    have ha' : (fun t => ∫ x, a (t, x) ∂ν) = fun t => -(deriv θ t * m t) := by
      funext t
      change (∫ x, -(deriv θ t) * (f t x * ψ x) ∂ν) = -(deriv θ t * m t)
      rw [integral_const_mul, neg_mul]
    have hb' : (fun t => ∫ x, b (t, x) ∂ν) = fun t => θ t * G t := by
      funext t
      change (∫ x, θ t * fluxPairing P σ U f Df (fun _ => ψ) t x ∂ν) = θ t * G t
      rw [integral_const_mul]
    have ha'' := ha.integral_prod_left
    have hb'' := hb.integral_prod_left
    rw [ha'] at ha''
    rw [hb'] at hb''
    calc
      (∫ z, residualIntegrand P σ U f Df (fun t x => θ t * ψ x) z.1 z.2 ∂μ.prod ν) =
          (∫ z, (a z + b z) ∂μ.prod ν) := by simp_rw [hpoint]
      _ = (∫ z, a z ∂μ.prod ν) + ∫ z, b z ∂μ.prod ν := integral_add ha hb
      _ = (∫ t, -(deriv θ t * m t) ∂μ) + ∫ t, θ t * G t ∂μ := by
        rw [integral_prod a ha, integral_prod b hb, ha', hb']
      _ = _ := (integral_add ha'' hb'').symm
  rw [weakResidual, hsplit, integrate_balance hT hG hθ hθT (hbal ψ hψ)]
  have heq : (∫ x in Ω, f₀ x * (θ 0 * ψ x)) = θ 0 * ∫ x in Ω, f₀ x * ψ x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  rw [heq, sub_self]

/-- The weak backward adjoint pairing for a state variation `g`. Time is integrated against
`∂ₜg`; the space diffusion uses the diagonal `σⱼ²/2` and the weak derivative witnesses `Dg`,
`Dp`. The drift multiplies `g` but has no multiplier `f` in the adjoint advection term.
The density and target occur only in the tracking term `α (f - fstar) g`. -/
noncomputable def adjointWeakIntegrand (P : Params) (σ : Fin 4 → ℝ) (α : ℝ)
    (U : ℝ → Fin 2 → ℝ) (fstar f p g : ℝ → E 4 → ℝ)
    (Dp Dg : Fin 4 → ℝ → E 4 → ℝ) (t : ℝ) (x : E 4) : ℝ :=
  p t x * deriv (fun s => g s x) t +
    (∑ j, (σ j ^ 2 / 2 * Dg j t x - drift P x (U t) j * g t x) * Dp j t x) +
    α * (f t x - fstar t x) * g t x

/-- A component of the dose coefficient of the Lagrangian: the corresponding dose penalty
`ν i * U t i` plus the weak residual paired with the unit variation in component `i`. This
is `νᵢ Uᵢ − ∫_Ω f Bᵢ · ∇p`, not a derivative of the PDE solution map. -/
noncomputable def doseGradient (P : Params) (Ω : Set (E 4)) (ν : Fin 2 → ℝ)
    (U : ℝ → Fin 2 → ℝ) (f p : ℝ → E 4 → ℝ) (t : ℝ) (i : Fin 2) : ℝ :=
  ν i * U t i + ∫ x in Ω,
    doseResidualIntegrand P (fun _ => Pi.single i 1) f p t x

/-- The two dose coefficients paired with an arbitrary direction reproduce the control-cost
variation at this time plus the integrated dose variation of the forward residual. -/
theorem sum_doseGradient_mul (P : Params) (Ω : Set (E 4)) (ν : Fin 2 → ℝ)
    (U V : ℝ → Fin 2 → ℝ) (f p : ℝ → E 4 → ℝ) (t : ℝ)
    (h : ∀ i, IntegrableOn (fun x => doseResidualIntegrand P (fun _ => Pi.single i 1) f p t x) Ω) :
    (∑ i, doseGradient P Ω ν U f p t i * V t i) =
      (∑ i, ν i * U t i * V t i) + ∫ x in Ω, doseResidualIntegrand P V f p t x := by
  have hd (x : E 4) : doseDrift P x (V t) =
      V t 0 • doseDrift P x (Pi.single 0 1) + V t 1 • doseDrift P x (Pi.single 1 1) := by
    unfold doseDrift
    simp only [drift_sub_drift_zero]
    ext j
    simp [PiLp.add_apply, PiLp.smul_apply]
  have hp (x : E 4) : doseResidualIntegrand P V f p t x =
      V t 0 * doseResidualIntegrand P (fun _ => Pi.single 0 1) f p t x +
      V t 1 * doseResidualIntegrand P (fun _ => Pi.single 1 1) f p t x := by
    unfold doseResidualIntegrand
    rw [hd]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    ring
  simp_rw [doseGradient, Fin.sum_univ_two, hp]
  rw [integral_add ((h 0).const_mul _) ((h 1).const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- The weak adjoint integrand is the state-direction term of the first variation plus the
full time derivative of `p g`, when both are differentiable at the time in question and `Dp`
is the classical spatial gradient of `p`. On integrating in time, the boundary contribution
is zero when `g(0) = 0` and `p(Tf) = 0`. -/
theorem adjointWeakIntegrand_eq_add_deriv (P : Params) (σ : Fin 4 → ℝ) (α : ℝ)
    (U : ℝ → Fin 2 → ℝ) (fstar f p g : ℝ → E 4 → ℝ)
    (Dg : Fin 4 → ℝ → E 4 → ℝ) {t : ℝ} {x : E 4}
    (hp : DifferentiableAt ℝ (fun s => p s x) t) (hg : DifferentiableAt ℝ (fun s => g s x) t) :
    adjointWeakIntegrand P σ α U fstar f p g (fun j s => partialDeriv j (p s)) Dg t x =
      residualIntegrand P σ U g Dg p t x + α * (f t x - fstar t x) * g t x +
        deriv (fun s => p s x * g s x) t := by
  rw [deriv_fun_mul hp hg]
  unfold adjointWeakIntegrand residualIntegrand fluxPairing
  ring

/-- The weak backward adjoint for this fixed pair of density and dose. `p` has its terminal
trace zero and square-integrable weak spatial derivatives `Dp`. The pairing vanishes for
smooth space-time tests that are zero near time zero and may meet the spatial boundary and
the terminal time. This formulation uses the natural conormal diffusion condition, not
ordinary normal differentiation. This predicate makes no existence or optimality assertion. -/
def IsWeakAdjoint (P : Params) (σ : Fin 4 → ℝ) (Ω : Set (E 4)) (Tf α : ℝ)
    (U : ℝ → Fin 2 → ℝ) (fstar f p : ℝ → E 4 → ℝ) (Dp : Fin 4 → ℝ → E 4 → ℝ) : Prop :=
  MemCSobolev 0 Tf Ω p ∧
    p Tf =ᵐ[volume.restrict Ω] 0 ∧
    MemLp (Function.uncurry p) 2 (volume.restrict (cylinder Tf Ω)) ∧
    (∀ j, MemLp (Function.uncurry (Dp j)) 2 (volume.restrict (cylinder Tf Ω))) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 Tf), ∀ j,
      IsWeakDerivOn Ω (Pi.single j 1) (p t) (Dp j t)) ∧
    ∀ g : ℝ → E 4 → ℝ, ContDiff ℝ ∞ (Function.uncurry g) →
      HasCompactSupport (Function.uncurry g) → tsupport (Function.uncurry g) ⊆ Ioi 0 ×ˢ univ →
      let a := Function.uncurry (adjointWeakIntegrand P σ α U fstar f p g Dp
        (fun j t => partialDeriv j (g t)))
      IntegrableOn a (cylinder Tf Ω) ∧ ∫ z in cylinder Tf Ω, a z = 0

end Domains.Biology.CancerGenomics.ColonCancerFokkerPlanck
