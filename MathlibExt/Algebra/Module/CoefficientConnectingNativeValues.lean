import MathlibExt.Algebra.Module.CoefficientConnectingZeroReflection

/-!
# Literal original-class values of the native coefficient connecting morphism

Keep the arbitrary ring, six independent module universes, the original readout squares,
the actual coefficient squares, and an original source section with its section equation.
The common carrier height is fixed for the whole diagram. The kernel and quotient charts
have already been earned from native kernel and cokernel universal properties.

These formulas give a pointwise readout and reconstruction of the native connecting map,
then identify its zero locus with actual original kernel-class lifting. They use the
original raw class map and do not presume coefficient-reader faithfulness or chart
invertibility. Source: the earned native chart equality and the original raw lift criterion.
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

/-- For the original class \(x\in\ker q_1\), the native connecting value read
through the two earned charts is exactly \(\Delta_\sigma(x)\). Source: the earned
morphism equality and the canonical `ULift.moduleEquiv` down readout. -/
theorem coefficientConnectingNativeδ_original_value (x : q₁.ker) :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ((coefficientConnectingCokernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom
      (S.δ ((coefficientConnectingKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom (ULift.up x)))).down =
      coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x := by
  exact congrArg (fun f => (f (ULift.up x)).down)
    (coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

/-- Conversely, every chosen native kernel element has the original value recovered
by the inverse earned kernel chart. The native image is obtained by lifting that raw
class value and applying the inverse earned quotient chart. Source: original value
normalization and both chart inverse identities. -/
theorem coefficientConnectingNativeδ_value_reconstruction :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ∀ y : S.L₀.X₃, S.δ y =
      (coefficientConnectingCokernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv
        (ULift.up (coefficientComparisonConnectingClass
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
          (((coefficientConnectingKernelChartIso
            f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv y).down))) := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hc := congrArg (fun f => eK.inv ≫ f ≫ eC.inv)
    (coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
  have hm : S.δ = eK.inv ≫ coefficientConnectingRawClassHom
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ ≫ eC.inv := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, comp_id] using hc
  intro y
  exact congrArg (fun f => f y) hm

/-- An individual original kernel class has zero native connecting image exactly
when its original raw class vanishes. Source: the normalized value and injectivity
of the earned quotient chart, rather than a faithful coefficient-reader premise. -/
theorem coefficientConnectingNativeδ_original_value_eq_zero_iff (x : q₁.ker) :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ ((coefficientConnectingKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom (ULift.up x)) = 0 ↔
      coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x = 0 := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hv := coefficientConnectingNativeδ_original_value
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x
  constructor
  · intro hz
    rw [hz] at hv
    simpa using hv.symm
  · intro hz
    apply (ModuleCat.mono_iff_injective eC.hom).1 inferInstance
    apply ULift.ext
    simpa using hv.trans hz

include hσ in
/-- The native connecting image of an original kernel class vanishes precisely
when there exists an actual lift through the first observation kernel. Source: the
pointwise chart reflection and the original raw kernel-lift criterion. -/
theorem coefficientConnectingNativeδ_original_lift_iff (x : q₁.ker) :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ ((coefficientConnectingKernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom (ULift.up x)) = 0 ↔
      ∃ a : (coefficientObservationQuotientMap f₀ f₀' τ β h₀).ker, π₀ a = x.val := by
  exact (coefficientConnectingNativeδ_original_value_eq_zero_iff
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x).trans
      (coefficientComparisonConnectingClass_lift_iff
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x)

end LinearMap
