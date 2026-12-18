import MathlibExt.Algebra.Module.CoefficientNativeProjectiveChosenKernelCokernel
import Mathlib.Tactic.Abel

/-!
# Original coefficient preimages detect native residual quotient classes

Keep the arbitrary ring, independent original coefficient modules, actual observation
squares and projective source second quotient. A representative in the target lost
kernel has zero projective residual class precisely when it has an original first
coefficient preimage. This is an individual class condition, not global coefficient surjectivity.

The actual chosen native cokernel projection detects the same condition through the
earned original quotient reader. No chart isomorphism or desired zero reflection is assumed.

Source: original projective sections, quotient universal properties and the earned
native residual-quotient projection characteristic.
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

/-- An original target lost-kernel quotient class belongs to the projective connecting
range exactly when its representative has an original first-coefficient preimage:
\([y]\in\operatorname{im}\Delta_P\iff\exists a,\ q_0(a)=y.val\).
Source: the actual original quotient square, earned projective section
and quotient universal law. -/
theorem coefficientProjectiveClass_range_iff_original_first_preimage (y : π₁.ker) :
    k.range.mkQ y ∈ (coefficientComparisonProjectiveConnectingClass
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).range ↔
      ∃ a : A ⧸ f₀.ker, q₀ a = y.val := by
  let σ := coefficientComparisonProjectiveSection f₀ f₁ r hr
  have hσ := coefficientComparisonProjectiveSection_comp f₀ f₁ r hr
  constructor
  · rintro ⟨x, hx⟩
    let v := coefficientComparisonSectionKernelLift
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x
    have he : k.range.mkQ v = k.range.mkQ y := hx
    have hm : v - y ∈ k.range := (Submodule.Quotient.eq k.range).1 he
    rcases hm with ⟨z, hz⟩
    refine ⟨σ x.val - z.val, ?_⟩
    have hv := congrArg Subtype.val hz
    change q₀ z.val = v.val - y.val at hv
    rw [map_sub, hv]
    change v.val - (v.val - y.val) = y.val
    abel
  · rintro ⟨a, ha⟩
    have hn := congrArg (fun f => f a)
      (coefficientComparisonProjection_naturality
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    change π₁ (q₀ a) = q₁ (π₀ a) at hn
    have hk : q₁ (π₀ a) = 0 := hn.symm.trans (by rw [ha]; exact y.property)
    let x : q₁.ker := ⟨π₀ a, hk⟩
    refine ⟨x, ?_⟩
    let v := coefficientComparisonSectionKernelLift
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x
    have hs : π₀ (σ x.val) = x.val := congrArg (fun f => f x.val) hσ
    let a₀ : π₀.ker := ⟨σ x.val - a, by
      change π₀ (σ x.val - a) = 0
      rw [map_sub, hs]
      exact sub_self (π₀ a)⟩
    have hm : k a₀ = v - y := by
      apply Subtype.ext
      change q₀ (σ x.val - a) = q₀ (σ x.val) - y.val
      rw [map_sub, ha]
    exact (Submodule.Quotient.eq k.range).2 ⟨a₀, hm⟩

include hP in
/-- The actual native cokernel projection of an original lost-kernel representative
vanishes exactly when that representative has an original first-coefficient preimage.
Source: chosen native residual-quotient zero reflection and the actual projective range criterion.
No chosen chart or connecting equality is supplied as an input. -/
theorem coefficientNativeProjectiveCokernel_original_representative_zero_iff
    (y : π₁.ker) :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    cokernel.π S.δ
      ((coefficientNativeCokernelClassEquiv
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm (k.range.mkQ y)) = 0 ↔
      ∃ a : A ⧸ f₀.ker, q₀ a = y.val := by
  have h := coefficientNativeProjectiveCokernel_projection_zero_iff
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ((coefficientNativeCokernelClassEquiv
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm (k.range.mkQ y))
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.trans (coefficientProjectiveClass_range_iff_original_first_preimage
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ y)

end LinearMap
