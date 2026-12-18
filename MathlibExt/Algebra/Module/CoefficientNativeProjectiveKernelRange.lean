import MathlibExt.Algebra.Module.CoefficientNativeProjectiveZeroReflection
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Original projective kernel and range transport of the native connecting map

The arbitrary ring, independent original coefficient worlds and projective source
quotient retain the actual original squares. Canonical kernel and quotient readers
are earned equivalences, and their native square is the actual projective class map.

Those original readers therefore carry the actual native kernel and range to the
original projective kernel and range. These equalities support native kernel and
cokernel computations without an assumed comparison isomorphism or exact coefficient functor.

Source: the projective native square and canonical reader bijectivity.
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

variable [hP : Projective (ModuleCat.of R (A ⧸ f₁.ker))]

/-- The earned original kernel reader maps the actual native connecting kernel
onto the original projective-class kernel: \(e_K(\ker\delta)=\ker\Delta_P\).
Source: the canonical projective square and bijectivity of both original readers. -/
theorem coefficientNativeKernelClassEquiv_map_nativeδ_ker :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ.hom.ker.map (coefficientNativeKernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).toLinearMap =
      (coefficientComparisonProjectiveConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).ker := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientNativeKernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let Δ := coefficientComparisonProjectiveConnectingClass
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have h := coefficientNativeProjectiveConnectingReader_native_square
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change S.δ y = 0 at hy
    have hv : eC (S.δ y) = Δ (eK y) := congrArg (fun f => f y) h
    change Δ (eK y) = 0
    exact hv.symm.trans (by rw [hy, map_zero])
  · intro hz
    change Δ z = 0 at hz
    refine ⟨eK.symm z, ?_, eK.apply_symm_apply z⟩
    change S.δ (eK.symm z) = 0
    apply eC.injective
    have hv : eC (S.δ (eK.symm z)) = Δ (eK (eK.symm z)) :=
      congrArg (fun f => f (eK.symm z)) h
    simpa only [eK.apply_symm_apply, hz, map_zero] using hv

/-- The earned quotient reader maps the actual native connecting range onto the
original projective connecting range: \(e_C(\operatorname{im}\delta)=\operatorname{im}\Delta_P\).
Source: the actual projective square and surjectivity of the original kernel reader. -/
theorem coefficientNativeCokernelClassEquiv_map_nativeδ_range :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.δ.hom.range.map (coefficientNativeCokernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).toLinearMap =
      (coefficientComparisonProjectiveConnectingClass
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).range := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientNativeKernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientNativeCokernelClassEquiv f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let Δ := coefficientComparisonProjectiveConnectingClass
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have h := coefficientNativeProjectiveConnectingReader_native_square
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨y, ⟨x, rfl⟩, hz⟩
    have hv : eC (S.δ x) = Δ (eK x) := congrArg (fun f => f x) h
    exact ⟨eK x, hv.symm.trans hz⟩
  · rintro ⟨x, hx⟩
    refine ⟨S.δ (eK.symm x), ⟨eK.symm x, rfl⟩, ?_⟩
    have hv : eC (S.δ (eK.symm x)) = Δ (eK (eK.symm x)) :=
      congrArg (fun f => f (eK.symm x)) h
    have hv' : eC (S.δ (eK.symm x)) = Δ x := by
      simpa only [eK.apply_symm_apply] using hv
    exact hv'.trans hx

end LinearMap
