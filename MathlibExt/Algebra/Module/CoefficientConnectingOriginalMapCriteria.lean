import MathlibExt.Algebra.Module.CoefficientComparisonConnectingClasses
import Mathlib.Tactic.Abel

/-!
# Sharp original kernel-lifting criteria for the coefficient connecting map

Keep an arbitrary ring and independently sized modules, the two readout squares,
the actual coefficient squares and an original source projection section. The raw
connecting map has no assumed comparison isomorphism or coefficient exactness.

Its injectivity and surjectivity can be read directly in the original quotients.
The first criterion kills projected original first-kernel classes. The second only
requires preimages of elements in the actual target projection kernel, allowing the
first coefficient map itself to fail global surjectivity.

Source: original connecting classes, their actual kernel-lift criterion, and native
module quotient universal properties.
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

local notation "Δ" => (coefficientComparisonConnectingClass
  f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

/-- The original connecting map is injective precisely when every actual first-kernel
class projects to zero, \(\pi_0(\ker q_0)=0\). This only uses the original section,
observation squares and raw lift criterion; no comparison isomorphism is a premise.
Source: the actual kernel-class lifting criterion and subtraction in the original modules. -/
theorem coefficientConnectingOriginal_injective_iff_projected_first_kernel_zero :
    Function.Injective Δ ↔ ∀ a : q₀.ker, π₀ a.val = 0 := by
  constructor
  · intro h a
    have hn := congrArg (fun f => f a.val)
      (coefficientComparisonProjection_naturality
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    change π₁ (q₀ a.val) = q₁ (π₀ a.val) at hn
    have hk : q₁ (π₀ a.val) = 0 := hn.symm.trans (by rw [a.property, map_zero])
    let x : q₁.ker := ⟨π₀ a.val, hk⟩
    have hx : Δ x = 0 := (coefficientComparisonConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x).2 ⟨a, rfl⟩
    exact congrArg Subtype.val (h (hx.trans Δ.map_zero.symm))
  · intro h x y hxy
    have hz : Δ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rcases (coefficientComparisonConnectingClass_lift_iff
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ (x - y)).1 hz with ⟨a, ha⟩
    apply Subtype.ext
    exact sub_eq_zero.mp (ha.symm.trans (h a))

/-- Original connecting surjectivity is equivalent to lifting each actual target
projection-kernel element through the original first coefficient map:
\(\Delta\text{ onto}\iff\ker\pi_1\subseteq\operatorname{im}q_0\).
This uses neither global surjectivity of \(q_0\) nor flatness.
Source: the actual original quotient square and the universal quotient by \(\operatorname{im}k\). -/
theorem coefficientConnectingOriginal_surjective_iff_target_kernel_lifts :
    Function.Surjective Δ ↔ ∀ y : π₁.ker, ∃ a : A ⧸ f₀.ker, q₀ a = y.val := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (k.range.mkQ y)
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
  · intro h z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective k.range z
    obtain ⟨a, ha⟩ := h y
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

/-- Original connecting bijectivity is characterized by its two actual kernel-lifting
conditions: \(\pi_0(\ker q_0)=0\) and \(\ker\pi_1\subseteq\operatorname{im}q_0\).
Source: the separately earned injectivity and surjectivity criteria; no desired
isomorphism, global coefficient surjectivity or faithful tensor reader is supplied. -/
theorem coefficientConnectingOriginal_bijective_iff_original_kernel_conditions :
    Function.Bijective Δ ↔
      (∀ a : q₀.ker, π₀ a.val = 0) ∧
      (∀ y : π₁.ker, ∃ a : A ⧸ f₀.ker, q₀ a = y.val) := by
  exact and_congr
    (coefficientConnectingOriginal_injective_iff_projected_first_kernel_zero
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)
    (coefficientConnectingOriginal_surjective_iff_target_kernel_lifts
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

end LinearMap
