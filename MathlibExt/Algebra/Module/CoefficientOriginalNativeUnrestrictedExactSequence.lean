import MathlibExt.Algebra.Module.CoefficientOriginalNativeUnrestrictedLifts

/-!
# Unrestricted original connecting exact sequences

The actual original readout and coefficient squares construct their native snake
input over an arbitrary ring. Original kernel and quotient charts, together with
native exactness, define the unrestricted original connecting class and earn its
individual original kernel-lift criterion.

Consequently the original kernel projection and unrestricted connecting class form
an exact pair and native short complex in a fixed common carrier category. No
source projectivity or global linear section is needed.

Source: the actual native connecting piece, its original lift criterion, and native
transport through canonical original module equivalences.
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

local notation "P" => (coefficientConnectingOriginalKernelProjection
  f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The unrestricted original connecting map kills every actual projected
first-kernel class. Source: the native-exactness original lift criterion with the
original class itself as lift; no projectivity or global linear section is required. -/
theorem coefficientOriginalNativeConnectingClass_comp_original_projection :
    (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).comp P = 0 := by
  apply LinearMap.ext
  intro a
  exact (coefficientOriginalNativeConnectingClass_lift_iff
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (P a)).2 ⟨a, rfl⟩

/-- The unrestricted original sequence is exact at its second kernel class module:
\(\ker D=\operatorname{im}P\). Source: native exactness of the actual chosen
connecting piece and the earned original kernel-lift criterion. -/
theorem coefficientOriginalNativeConnectingClass_original_projection_exact :
    Function.Exact P
      (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) := by
  intro x
  constructor
  · intro hx
    rcases (coefficientOriginalNativeConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x).1 hx with ⟨a, ha⟩
    exact ⟨a, Subtype.ext ha⟩
  · rintro ⟨a, rfl⟩
    exact (coefficientOriginalNativeConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ (P a)).2 ⟨a, rfl⟩

/-- The unrestricted original kernel-class short complex uses its actual original
projection and native connecting class in one fixed common carrier category.
Source: the actual original kernel projection and earned zero composite. -/
def coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH} :
    ShortComplex (ModuleCat.{max uH (max uA uA')} R) :=
  ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₀.ker ≃ₗ[R] q₀.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₁.ker ≃ₗ[R] q₁.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range) ≃ₗ[R]
      (π₁.ker ⧸ k.range)) P
    (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientOriginalNativeConnectingClass_comp_original_projection
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The unrestricted original kernel-class complex is exact without a global
source section. Source: its native-exactness original lift criterion and native
transport of the exact original pair through canonical module equivalences. -/
theorem coefficientOriginalNativeKernelClassComplex_exact :
    (coefficientOriginalNativeKernelClassComplex.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).Exact :=
  ModuleCat.shortComplexOfConj_exact
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₀.ker ≃ₗ[R] q₀.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} q₁.ker ≃ₗ[R] q₁.ker)
    (ULift.moduleEquiv : ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range) ≃ₗ[R]
      (π₁.ker ⧸ k.range)) P
    (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    (coefficientOriginalNativeConnectingClass_original_projection_exact
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The unrestricted original connecting class equals the actual chosen native
connecting map in its two earned original charts. This is a conclusion of the
native class definition, not an assumed comparison or section identity. -/
theorem coefficientOriginalNativeConnectingClass_isomorphic_coordinates :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom ≫
        S.δ ≫ (coefficientConnectingCokernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom =
      toCommonULiftHom.{uR, uA, uA', uH}
        (coefficientOriginalNativeConnectingClass.{uR, uA, uA', uB, uB', uC, uC', uH}
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end LinearMap
