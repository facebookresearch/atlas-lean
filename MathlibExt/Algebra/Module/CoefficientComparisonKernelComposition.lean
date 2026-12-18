import MathlibExt.Algebra.Module.CoefficientObservationComposition

/-!
# Identity and composition on actual lost coefficient kernels

Three original coefficient readout squares and two successive coefficient-observation
squares give the actual quotient maps and lost-kernel maps. The composite observation
squares are earned by linear composition. The native kernel-subtype readouts then show
that the actual lost-kernel maps preserve identity and ordered composition.

All module carrier universes remain independent. No map of kernels or composition law
is supplied as an additional premise.
-/

noncomputable section

namespace LinearMap

universe uR uA₀ uA₁ uA₂ uB₀ uB₁ uB₂ uC₀ uC₁ uC₂

variable {R : Type uR} [Ring R]
  {A₀ : Type uA₀} [AddCommGroup A₀] [Module R A₀]
  {A₁ : Type uA₁} [AddCommGroup A₁] [Module R A₁]
  {A₂ : Type uA₂} [AddCommGroup A₂] [Module R A₂]
  {B₀ : Type uB₀} [AddCommGroup B₀] [Module R B₀]
  {B₁ : Type uB₁} [AddCommGroup B₁] [Module R B₁]
  {B₂ : Type uB₂} [AddCommGroup B₂] [Module R B₂]
  {C₀ : Type uC₀} [AddCommGroup C₀] [Module R C₀]
  {C₁ : Type uC₁} [AddCommGroup C₁] [Module R C₁]
  {C₂ : Type uC₂} [AddCommGroup C₂] [Module R C₂]

/-- The original identity coefficient square induces identity on its actual lost kernel. -/
theorem coefficientComparisonKernelMap_id
    (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₀ →ₗ[R] C₀) (r : B₀ →ₗ[R] C₀) (hr : r.comp f₀ = f₁) :
    coefficientComparisonKernelMap f₀ f₁ r hr f₀ f₁ r hr LinearMap.id LinearMap.id LinearMap.id
        (by simp) (by simp) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact congrArg (fun f => f a.val) (coefficientObservationQuotientMap_id f₀)

/-- Successive actual coefficient lost-kernel maps equal the map of the original
composite coefficient square, whose observation equations are earned by composition. -/
theorem coefficientComparisonKernelMap_comp
    (f₀₀ : A₀ →ₗ[R] B₀) (f₀₁ : A₀ →ₗ[R] C₀) (r₀ : B₀ →ₗ[R] C₀)
    (hr₀ : r₀.comp f₀₀ = f₀₁)
    (f₁₀ : A₁ →ₗ[R] B₁) (f₁₁ : A₁ →ₗ[R] C₁) (r₁ : B₁ →ₗ[R] C₁)
    (hr₁ : r₁.comp f₁₀ = f₁₁)
    (f₂₀ : A₂ →ₗ[R] B₂) (f₂₁ : A₂ →ₗ[R] C₂) (r₂ : B₂ →ₗ[R] C₂)
    (hr₂ : r₂.comp f₂₀ = f₂₁)
    (τ₀ : A₀ →ₗ[R] A₁) (τ₁ : A₁ →ₗ[R] A₂)
    (β₀ : B₀ →ₗ[R] B₁) (β₁ : B₁ →ₗ[R] B₂)
    (γ₀ : C₀ →ₗ[R] C₁) (γ₁ : C₁ →ₗ[R] C₂)
    (h₀₀ : f₁₀.comp τ₀ = β₀.comp f₀₀) (h₀₁ : f₁₁.comp τ₀ = γ₀.comp f₀₁)
    (h₁₀ : f₂₀.comp τ₁ = β₁.comp f₁₀) (h₁₁ : f₂₁.comp τ₁ = γ₁.comp f₁₁) :
    coefficientComparisonKernelMap f₀₀ f₀₁ r₀ hr₀ f₂₀ f₂₁ r₂ hr₂
        (τ₁.comp τ₀) (β₁.comp β₀) (γ₁.comp γ₀)
        (coefficientObservationSquare_comp f₀₀ f₁₀ f₂₀ τ₀ τ₁ β₀ β₁ h₀₀ h₁₀)
        (coefficientObservationSquare_comp f₀₁ f₁₁ f₂₁ τ₀ τ₁ γ₀ γ₁ h₀₁ h₁₁) =
      (coefficientComparisonKernelMap f₁₀ f₁₁ r₁ hr₁ f₂₀ f₂₁ r₂ hr₂
        τ₁ β₁ γ₁ h₁₀ h₁₁).comp
          (coefficientComparisonKernelMap f₀₀ f₀₁ r₀ hr₀ f₁₀ f₁₁ r₁ hr₁
            τ₀ β₀ γ₀ h₀₀ h₀₁) := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact congrArg (fun f => f a.val)
    (coefficientObservationQuotientMap_comp f₀₀ f₁₀ f₂₀ τ₀ τ₁ β₀ β₁ h₀₀ h₁₀)

end LinearMap
