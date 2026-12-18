import MathlibExt.Algebra.Module.CoefficientConnectingNativeChartIsomorphisms

/-!
# Original linear class readers for the chosen native connecting terms

Keep the arbitrary ring, six independent raw module universes, actual readout squares,
coefficient squares and fixed common carrier height. The native kernel and cokernel
charts were earned from their original universal properties.

Native isomorphism-to-linear-equivalence conversion and canonical down readouts now
identify the chosen native terms directly with the original kernel and quotient class
modules. These readers take no chart or expected-isomorphism argument. Their inverse
maps retain the original class representatives.

Source: earned original kernel/quotient charts, native `CategoryTheory.Iso.toLinearEquiv`
and `ULift.moduleEquiv`.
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

/-- The chosen native right-kernel term has an earned linear equivalence to the
original class module \(\ker q_1\). No chart argument or comparison isomorphism is
supplied. Source: the actual kernel chart and native `Iso.toLinearEquiv` followed
by the canonical original `ULift.moduleEquiv` down readout. -/
def coefficientNativeKernelClassEquiv.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.L₀.X₃ ≃ₗ[R] q₁.ker :=
  (coefficientConnectingKernelChartIso
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm.toLinearEquiv.trans ULift.moduleEquiv

/-- The chosen native left-cokernel term has an earned linear equivalence to the
original quotient \(\operatorname{coker}k\). Source: the actual quotient chart,
native `Iso.toLinearEquiv`, and the canonical common-carrier down readout. -/
def coefficientNativeCokernelClassEquiv.{uR, uA, uA', uB, uB', uC, uC', uH} :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.L₃.X₁ ≃ₗ[R] π₁.ker ⧸ k.range :=
  (coefficientConnectingCokernelChartIso
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).toLinearEquiv.trans ULift.moduleEquiv

/-- A chosen native kernel element reads as the down coordinate of its actual
inverse kernel chart. Source: the literal native and canonical equivalence maps. -/
theorem coefficientNativeKernelClassEquiv_apply :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₀.X₃, coefficientNativeKernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y =
        ((coefficientConnectingKernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv y).down := fun _ => rfl

/-- The inverse kernel class reader embeds the literal original class into the
chosen native kernel term. Source: the actual hom of the earned kernel chart. -/
theorem coefficientNativeKernelClassEquiv_symm_apply (x : q₁.ker) :
    (coefficientNativeKernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm x =
        (coefficientConnectingKernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom (ULift.up x) := rfl

/-- A chosen native cokernel element reads as the original down coordinate of its
actual quotient chart. Source: the literal native hom and canonical module equivalence. -/
theorem coefficientNativeCokernelClassEquiv_apply :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₃.X₁, coefficientNativeCokernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y =
        ((coefficientConnectingCokernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom y).down := fun _ => rfl

/-- The inverse quotient reader embeds the literal original quotient class into
the chosen native cokernel term. Source: the actual inverse earned quotient chart. -/
theorem coefficientNativeCokernelClassEquiv_symm_apply (x : π₁.ker ⧸ k.range) :
    (coefficientNativeCokernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm x =
        (coefficientConnectingCokernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv (ULift.up x) := rfl

/-- The chosen native kernel inclusion has the literal original class value:
\(e_K(y).val=(S.v_{01,3}(y)).down\).
Source: the earned inverse kernel-chart inclusion characteristic. -/
theorem coefficientNativeKernelClassEquiv_original_inclusion :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₀.X₃, (coefficientNativeKernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y).val = (S.v₀₁.τ₃ y).down := by
  intro y
  exact congrArg (fun f => (f y).down) (coefficientConnectingKernelChartIso_inv_comp
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

/-- The chosen native quotient projection of an original lost-kernel representative
reads as its literal original quotient class. Source: the earned quotient-chart
projection characteristic and canonical original down readout. -/
theorem coefficientNativeCokernelClassEquiv_original_projection (y : π₁.ker) :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
      (S.v₂₃.τ₁ (ULift.up y)) = k.range.mkQ y := by
  exact congrArg (fun f => (f (ULift.up y)).down)
    (coefficientConnectingCokernelChartIso_comp_hom
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)

end LinearMap
