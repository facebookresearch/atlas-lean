import MathlibExt.Algebra.Module.CoefficientConnectingNativeValues

/-!
# Monomorphism and epimorphism criteria for the native connecting map

The original coefficient squares and source section give an actual raw connecting
linear map. Its equality with the chosen native connecting map in two earned chart
isomorphisms turns native mono/epi questions into original injectivity/surjectivity
questions. These are criteria, not extra comparison or exactness assumptions.

Source: the original chart equality, native chart cancellation, native module-category
mono/epi criteria, and the canonical common-ULift down/up reflection lemmas.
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
local notation "q₁" => (coefficientObservationQuotientMap f₁ f₁' τ γ h₁)
local notation "k" => (coefficientComparisonKernelMap f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

variable (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id)

/-- The actual native connecting map is monic precisely when the original raw
connecting linear map is injective. Source: the earned kernel/quotient charts,
canonical common-ULift injectivity reflection, and native `ModuleCat.mono_iff_injective`.
No coefficient-reader faithfulness is an assumption. -/
theorem coefficientConnectingNativeδ_mono_iff_original_injective :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    Mono S.δ ↔ Function.Injective
      (coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ) := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hc := coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
  have hm := isomorphicChart_mono_iff eK eC S.δ
  rw [hc] at hm
  exact hm.symm.trans ((ModuleCat.mono_iff_injective _).trans
    (toCommonULiftHom_injective_iff.{uR, uA, uA', uH}
      (coefficientComparisonConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)))

/-- The actual native connecting map is epic precisely when the original raw
connecting map is surjective. Source: the earned chart isomorphisms, canonical
common-ULift surjectivity reflection, and native `ModuleCat.epi_iff_surjective`.
This is a criterion, with no asserted last epimorphism or flatness hypothesis. -/
theorem coefficientConnectingNativeδ_epi_iff_original_surjective :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    Epi S.δ ↔ Function.Surjective
      (coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ) := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hc := coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
  have he := isomorphicChart_epi_iff eK eC S.δ
  rw [hc] at he
  exact he.symm.trans ((ModuleCat.epi_iff_surjective _).trans
    (toCommonULiftHom_surjective_iff.{uR, uA, uA', uH}
      (coefficientComparisonConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)))

end LinearMap
