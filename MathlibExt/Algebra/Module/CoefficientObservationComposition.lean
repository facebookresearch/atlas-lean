import MathlibExt.Algebra.Module.CoefficientComparisonNaturality

/-!
# Identity and composition of original observation quotient maps

Use an arbitrary ring `R` and independently sized modules. Each actual observation square
\(f'\tau=\beta f\) earns its kernel containment and native quotient map.
The identity square gives the identity map, and two successive squares give the actual
composite square. Their quotient maps compose on the same original representatives.

Source: native `Submodule.mapQ`, linear composition and quotient representatives.
-/

noncomputable section

namespace LinearMap

universe uR uA₀ uA₁ uA₂ uB₀ uB₁ uB₂

variable {R : Type uR} [Ring R]
  {A₀ : Type uA₀} [AddCommGroup A₀] [Module R A₀]
  {A₁ : Type uA₁} [AddCommGroup A₁] [Module R A₁]
  {A₂ : Type uA₂} [AddCommGroup A₂] [Module R A₂]
  {B₀ : Type uB₀} [AddCommGroup B₀] [Module R B₀]
  {B₁ : Type uB₁} [AddCommGroup B₁] [Module R B₁]
  {B₂ : Type uB₂} [AddCommGroup B₂] [Module R B₂]

/-- The original identity observation square induces the identity quotient map. -/
theorem coefficientObservationQuotientMap_id (f : A₀ →ₗ[R] B₀) :
    coefficientObservationQuotientMap f f LinearMap.id LinearMap.id (by simp) =
      LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨a⟩
  rfl

/-- Two actual observation squares give the original composite square
\(f_2(\upsilon\tau)=(\gamma\beta)f_0\). -/
theorem coefficientObservationSquare_comp
    (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂)
    (τ : A₀ →ₗ[R] A₁) (υ : A₁ →ₗ[R] A₂)
    (β : B₀ →ₗ[R] B₁) (γ : B₁ →ₗ[R] B₂)
    (h₀ : f₁.comp τ = β.comp f₀) (h₁ : f₂.comp υ = γ.comp f₁) :
    f₂.comp (υ.comp τ) = (γ.comp β).comp f₀ := by
  calc
    f₂.comp (υ.comp τ) = (f₂.comp υ).comp τ := (LinearMap.comp_assoc _ _ _).symm
    _ = (γ.comp f₁).comp τ := by rw [h₁]
    _ = γ.comp (f₁.comp τ) := LinearMap.comp_assoc _ _ _
    _ = γ.comp (β.comp f₀) := by rw [h₀]
    _ = (γ.comp β).comp f₀ := (LinearMap.comp_assoc _ _ _).symm

/-- Quotient maps for actual observation squares preserve ordered composition. The
composite kernel containment comes from the earned original composite square. -/
theorem coefficientObservationQuotientMap_comp
    (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁) (f₂ : A₂ →ₗ[R] B₂)
    (τ : A₀ →ₗ[R] A₁) (υ : A₁ →ₗ[R] A₂)
    (β : B₀ →ₗ[R] B₁) (γ : B₁ →ₗ[R] B₂)
    (h₀ : f₁.comp τ = β.comp f₀) (h₁ : f₂.comp υ = γ.comp f₁) :
    coefficientObservationQuotientMap f₀ f₂ (υ.comp τ) (γ.comp β)
        (coefficientObservationSquare_comp f₀ f₁ f₂ τ υ β γ h₀ h₁) =
      (coefficientObservationQuotientMap f₁ f₂ υ γ h₁).comp
        (coefficientObservationQuotientMap f₀ f₁ τ β h₀) := by
  apply LinearMap.ext
  rintro ⟨a⟩
  rfl

/-- Original observation isomorphisms with an actual inverse observation square give
inverse quotient maps. This conclusion uses the coefficient inverse equations. -/
theorem coefficientObservationQuotientMap_inverse
    (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁)
    (τ : A₀ ≃ₗ[R] A₁) (β : B₀ ≃ₗ[R] B₁)
    (h₀ : f₁.comp τ.toLinearMap = β.toLinearMap.comp f₀)
    (h₁ : f₀.comp τ.symm.toLinearMap = β.symm.toLinearMap.comp f₁) :
    (coefficientObservationQuotientMap f₁ f₀ τ.symm.toLinearMap β.symm.toLinearMap h₁).comp
      (coefficientObservationQuotientMap f₀ f₁ τ.toLinearMap β.toLinearMap h₀) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨a⟩
  change f₀.ker.mkQ (τ.symm (τ a)) = f₀.ker.mkQ a
  rw [τ.symm_apply_apply]

/-- An original observation isomorphism square earns its actual inverse square; it is
not an additional naturality or quotient-isomorphism premise. -/
theorem coefficientObservationSquare_inverse
    (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁)
    (τ : A₀ ≃ₗ[R] A₁) (β : B₀ ≃ₗ[R] B₁)
    (h : f₁.comp τ.toLinearMap = β.toLinearMap.comp f₀) :
    f₀.comp τ.symm.toLinearMap = β.symm.toLinearMap.comp f₁ := by
  apply LinearMap.ext
  intro a
  have hc := congrArg (fun f => f (τ.symm a)) h
  change f₁ (τ (τ.symm a)) = β (f₀ (τ.symm a)) at hc
  rw [τ.apply_symm_apply] at hc
  simpa using (congrArg β.symm hc).symm

/-- Actual coefficient and observation isomorphisms give a bijective original quotient
map, using the inverse square earned from the single original square. -/
theorem coefficientObservationQuotientMap_bijective
    (f₀ : A₀ →ₗ[R] B₀) (f₁ : A₁ →ₗ[R] B₁)
    (τ : A₀ ≃ₗ[R] A₁) (β : B₀ ≃ₗ[R] B₁)
    (h : f₁.comp τ.toLinearMap = β.toLinearMap.comp f₀) :
    Function.Bijective (coefficientObservationQuotientMap f₀ f₁ τ.toLinearMap β.toLinearMap h) := by
  have hi := coefficientObservationSquare_inverse f₀ f₁ τ β h
  have hl := coefficientObservationQuotientMap_inverse f₀ f₁ τ β h hi
  have hr := coefficientObservationQuotientMap_inverse f₁ f₀ τ.symm β.symm hi h
  constructor
  · intro x y hxy
    have he := congrArg (coefficientObservationQuotientMap f₁ f₀
      τ.symm.toLinearMap β.symm.toLinearMap hi) hxy
    exact (congrArg (fun f => f x) hl).symm.trans (he.trans (congrArg (fun f => f y) hl))
  · intro x
    exact ⟨coefficientObservationQuotientMap f₁ f₀ τ.symm.toLinearMap β.symm.toLinearMap hi x,
      congrArg (fun f => f x) hr⟩

end LinearMap
