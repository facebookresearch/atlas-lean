import MathlibExt.Algebra.Module.CoefficientComparisonProjectiveSection
import MathlibExt.Algebra.Module.CoefficientComparisonNaturality

/-!
# Original coefficient connecting classes from actual sections

Use the two original readout squares and their coefficient-observation squares. They give
\(q_0,q_1,k\) and \(\pi_1q_0=q_1\pi_0\). An actual source section
\(\sigma:A/\ker f_1\to A/\ker f_0\), with \(\pi_0\sigma=1\), lifts a class in
\(\ker q_1\) to the target lost kernel through \(q_0\sigma\).

Its class in \(\operatorname{coker}k=(\ker\pi_1)/\operatorname{range}k\) is the original
coefficient lifting obstruction. It vanishes exactly when the original class lifts through
the kernel of `q₀`. The native projective section can provide `σ`; the formula itself keeps
the actual section and its original equation explicit.

Source: original quotient naturality, native subtype kernels and module quotient cokernels.
-/

noncomputable section

namespace LinearMap

universe uR uA uA' uB uB' uC uC'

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
/-- The actual section lift lands in the original target lost kernel:
\(x\mapsto q_0\sigma x:\ker q_1\to\ker\pi_1\). -/
def coefficientComparisonSectionKernelLift : q₁.ker →ₗ[R] π₁.ker where
  toFun x := ⟨q₀ (σ x), by
    have hc := congrArg (fun f => f (σ x))
      (coefficientComparisonProjection_naturality f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁)
    have hs := congrArg (fun f => f x.val) hσ
    change π₀ (σ x) = x.val at hs
    change π₁ (q₀ (σ x)) = 0
    change π₁ (q₀ (σ x)) = q₁ (π₀ (σ x)) at hc
    rw [hc, hs]
    exact x.property⟩
  map_add' x y := Subtype.ext ((q₀.comp σ).map_add x y)
  map_smul' c x := Subtype.ext ((q₀.comp σ).map_smul c x)

include hσ in
/-- The original connecting class is the actual quotient of the section kernel lift
by the image of the original lost-kernel map. -/
def coefficientComparisonConnectingClass : q₁.ker →ₗ[R] π₁.ker ⧸ k.range :=
  k.range.mkQ.comp
    (coefficientComparisonSectionKernelLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ)

/-- The literal original section lift is the representative of the connecting class. -/
theorem coefficientComparisonConnectingClass_apply (x : q₁.ker) :
    coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x =
      k.range.mkQ
        (coefficientComparisonSectionKernelLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x) := rfl

/-- Vanishing of the connecting class is membership of the actual section lift in
the image of the original lost-kernel map. -/
theorem coefficientComparisonConnectingClass_eq_zero_iff (x : q₁.ker) :
    coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x = 0 ↔
      coefficientComparisonSectionKernelLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x
        ∈ k.range := Submodule.Quotient.mk_eq_zero

/-- The connecting class vanishes exactly when its original coefficient class lifts
through the kernel of the first observation quotient map. -/
theorem coefficientComparisonConnectingClass_lift_iff (x : q₁.ker) :
    coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x = 0 ↔
      ∃ a : q₀.ker, π₀ a = x.val := by
  rw [coefficientComparisonConnectingClass_eq_zero_iff]
  constructor
  · rintro ⟨z, hz⟩
    have he : q₀ z = q₀ (σ x) := congrArg Subtype.val hz
    have hs := congrArg (fun f => f x.val) hσ
    change π₀ (σ x) = x.val at hs
    refine ⟨⟨σ x - z, ?_⟩, ?_⟩
    · change q₀ (σ x - z) = 0
      rw [map_sub, he, sub_self]
    · change π₀ (σ x - z) = x.val
      rw [map_sub, z.property, sub_zero, hs]
  · rintro ⟨a, ha⟩
    have hs := congrArg (fun f => f x.val) hσ
    change π₀ (σ x) = x.val at hs
    refine ⟨⟨σ x - a, ?_⟩, ?_⟩
    · change π₀ (σ x - a) = 0
      rw [map_sub, hs, ha, sub_self]
    · apply Subtype.ext
      change q₀ (σ x - a) = q₀ (σ x)
      rw [map_sub, a.property, sub_zero]

/-- The actual connecting class does not depend on the chosen original section. Two
section lifts differ by the image of the original lost-kernel map. -/
theorem coefficientComparisonConnectingClass_independent
    (σ' : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ' : π₀.comp σ' = LinearMap.id) :
    coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ =
      coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ' hσ' := by
  apply LinearMap.ext
  intro x
  have hs := congrArg (fun f => f x.val) hσ
  have hs' := congrArg (fun f => f x.val) hσ'
  change π₀ (σ x) = x.val at hs
  change π₀ (σ' x) = x.val at hs'
  let z : π₀.ker := ⟨σ x - σ' x, by
    change π₀ (σ x - σ' x) = 0
    rw [map_sub, hs, hs', sub_self]⟩
  have hz :
      coefficientComparisonSectionKernelLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ x -
          coefficientComparisonSectionKernelLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ' hσ' x
        ∈ k.range := by
    refine ⟨z, ?_⟩
    apply Subtype.ext
    change q₀ (σ x - σ' x) = q₀ (σ x) - q₀ (σ' x)
    exact map_sub _ _ _
  have hq := Submodule.Quotient.mk_eq_zero.mpr hz
  apply sub_eq_zero.mp
  simpa only [coefficientComparisonConnectingClass, LinearMap.comp_apply, map_sub] using hq

section ProjectiveOriginalClasses

variable [CategoryTheory.Projective (ModuleCat.of R (A ⧸ f₁.ker))]

/-- Projectivity of the actual original coefficient quotient supplies the section input
to the connecting class, using the earned quotient epimorphism. -/
def coefficientComparisonProjectiveConnectingClass : q₁.ker →ₗ[R] π₁.ker ⧸ k.range :=
  coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr)

/-- The projective connecting class vanishes exactly when the original coefficient
class lifts through the first observation kernel. -/
theorem coefficientComparisonProjectiveConnectingClass_lift_iff (x : q₁.ker) :
    coefficientComparisonProjectiveConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ x = 0 ↔
      ∃ a : q₀.ker, π₀ a = x.val :=
  coefficientComparisonConnectingClass_lift_iff f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr) x

/-- An actual alternative original section gives the same projective connecting class,
so the obstruction is independent of the native projective factor-through choice. -/
theorem coefficientComparisonProjectiveConnectingClass_eq_section :
    coefficientComparisonProjectiveConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ =
      coefficientComparisonConnectingClass f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ :=
  coefficientComparisonConnectingClass_independent f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientComparisonProjectiveSection f₀ f₁ r hr)
    (coefficientComparisonProjectiveSection_comp f₀ f₁ r hr) σ hσ

end ProjectiveOriginalClasses

end LinearMap
