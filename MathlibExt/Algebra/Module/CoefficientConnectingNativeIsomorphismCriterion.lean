import MathlibExt.Algebra.Module.CoefficientConnectingNativeMapCriteria
import MathlibExt.Algebra.Module.CoefficientConnectingOriginalMapCriteria
import Mathlib.CategoryTheory.Balanced

/-!
# A native connecting isomorphism criterion in original coefficient kernels

Keep the original ring/module worlds, readout and coefficient squares and source
projection section. The common-ULift charts and native mono/epi normalization were
earned from the actual kernel and quotient universal properties. The original
coefficient data and literal quotient maps retain their original representatives.

Actual original kernel conditions then characterize the chosen native connecting
isomorphism. Source: earned chart reflection, the original lift and range criteria,
and native balancedness of the actual module category.
-/

noncomputable section

namespace LinearMap

open CategoryTheory CategoryTheory.Limits

universe uR uA uA' uB uB' uC uC' uH

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {A' : Type uA'} [AddCommGroup A'] [Module R A']
  {B : Type uB} [AddCommGroup B] [Module R B]
  {B' : Type uB'} [AddCommGroup B'] [Module R B']
  {C : Type uC} [AddCommGroup C] [Module R C]
  {C' : Type uC'} [AddCommGroup C'] [Module R C']
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (hr : r.comp f₀ = f₁)
  (f₀' : A' →ₗ[R] B') (f₁' : A' →ₗ[R] C') (r' : B' →ₗ[R] C') (hr' : r'.comp f₀' = f₁')
  (τ : A →ₗ[R] A') (β : B →ₗ[R] B') (γ : C →ₗ[R] C')
  (h₀ : f₀'.comp τ = β.comp f₀) (h₁ : f₁'.comp τ = γ.comp f₁)

local notation "π₀" => (coefficientComparisonProjection f₀ f₁ r hr)
local notation "π₁" => (coefficientComparisonProjection f₀' f₁' r' hr')
local notation "q₀" => (coefficientObservationQuotientMap f₀ f₀' τ β h₀)
local notation "q₁" => (coefficientObservationQuotientMap f₁ f₁' τ γ h₁)
local notation "k" => (coefficientComparisonKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

variable (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id)

include hσ in
/-- The chosen native connecting morphism is an isomorphism exactly under its actual
original kernel conditions: \(\pi_0(\ker q_0)=0\) and
\(\ker\pi_1\subseteq\operatorname{im}q_0\). No chart or connecting isomorphism,
coefficient-reader faithfulness, global surjectivity or flatness is supplied.
Source: the earned chart mono/epi criteria, original kernel-lifting criteria, and
native balancedness of the actual module category. -/
theorem coefficientConnectingNativeδ_isIso_iff_original_kernel_conditions :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    IsIso S.δ ↔ (∀ a : q₀.ker, π₀ a.val = 0) ∧
      (∀ y : π₁.ker, ∃ a : A ⧸ f₀.ker, q₀ a = y.val) := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  rw [isIso_iff_mono_and_epi]
  exact and_congr
    ((coefficientConnectingNativeδ_mono_iff_original_injective
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ).trans
      (coefficientConnectingOriginal_injective_iff_projected_first_kernel_zero
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ))
    ((coefficientConnectingNativeδ_epi_iff_original_surjective
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ).trans
      (coefficientConnectingOriginal_surjective_iff_target_kernel_lifts
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ))

end LinearMap
