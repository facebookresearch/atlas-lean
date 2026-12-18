import MathlibExt.Algebra.Module.CoefficientConnectingNativeCoordinates

/-!
# Earned original kernel and cokernel chart isomorphisms

Keep the original readout and coefficient-observation squares, and one common carrier
height for the whole diagram. The common-ULift raw kernel pair has an earned limit and
the raw quotient pair an earned colimit. Native uniqueness identifies them with the
chosen kernel and cokernel rows of the actual coefficient snake input.

Their hom characteristics retain the original inclusion and quotient projection. The
native snake connecting map in these isomorphism coordinates equals the original raw
connecting class. Chart invertibility and that equality are conclusions.

Source: native uniqueness of limits/colimits, the earned common-ULift charts, and native
`SnakeInput.δ_eq` applied to the actual original section lifting squares.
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

/-- The original raw kernel in common coordinates identifies with the actual chosen
native kernel row through uniqueness of their two earned limit cones. -/
def coefficientConnectingKernelChartIso :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    ModuleCat.of R (ULift.{max uH (max uA uA')} q₁.ker) ≅ S.L₀.X₃ := by
  exact (commonULiftKernelIsLimit.{uR, uA, uA', uH} q₁).conePointUniqueUpToIso
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₀τ₃

/-- The chosen native cokernel row identifies with the original raw quotient through
uniqueness of the two earned cokernel cocones. -/
def coefficientConnectingCokernelChartIso :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.L₃.X₁ ≅ ModuleCat.of R (ULift.{max uH (max uA uA')} (π₁.ker ⧸ k.range)) := by
  exact (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₃τ₁.coconePointUniqueUpToIso
      (commonULiftCokernelIsColimit.{uR, uA, uA', uH} k)

/-- The earned kernel chart retains the original raw inclusion as its hom characteristic. -/
theorem coefficientConnectingKernelChartIso_hom_comp :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom ≫
        S.v₀₁.τ₃ =
      coefficientConnectingKernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ := by
  exact (commonULiftKernelIsLimit.{uR, uA, uA', uH} q₁).conePointUniqueUpToIso_hom_comp
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₀τ₃ WalkingParallelPair.zero

/-- The earned cokernel chart retains the original raw quotient as its hom characteristic. -/
theorem coefficientConnectingCokernelChartIso_comp_hom :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    S.v₂₃.τ₁ ≫ (coefficientConnectingCokernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom =
      coefficientConnectingCokernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ := by
  exact (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₃τ₁.comp_coconePointUniqueUpToIso_hom
      (commonULiftCokernelIsColimit.{uR, uA, uA', uH} k) WalkingParallelPair.one

/-- The inverse of the earned kernel chart recovers the original raw inclusion from
the chosen native inclusion. This specifies its actual coordinate readout. -/
theorem coefficientConnectingKernelChartIso_inv_comp :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv ≫
        coefficientConnectingKernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ =
      S.v₀₁.τ₃ := by
  exact (commonULiftKernelIsLimit.{uR, uA, uA', uH} q₁).conePointUniqueUpToIso_inv_comp
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₀τ₃ WalkingParallelPair.zero

/-- The inverse of the earned cokernel chart recovers the chosen native projection
from the original raw quotient projection. -/
theorem coefficientConnectingCokernelChartIso_comp_inv :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    coefficientConnectingCokernelCoordinate f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ ≫
        (coefficientConnectingCokernelChartIso
          f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).inv = S.v₂₃.τ₁ := by
  exact (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).h₃τ₁.comp_coconePointUniqueUpToIso_inv
      (commonULiftCokernelIsColimit.{uR, uA, uA', uH} k) WalkingParallelPair.one

variable (σ : A ⧸ f₁.ker →ₗ[R] A ⧸ f₀.ker) (hσ : π₀.comp σ = LinearMap.id)

/-- In the two earned original chart isomorphisms, the chosen native connecting map
is exactly the original raw coefficient connecting class. -/
theorem coefficientConnectingRawClass_eq_nativeδ_isomorphicCharts :
    let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
    (coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom ≫
      S.δ ≫ (coefficientConnectingCokernelChartIso
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).hom =
      coefficientConnectingRawClassHom f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ := by
  let S := coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eK := coefficientConnectingKernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let eC := coefficientConnectingCokernelChartIso f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  let x₂ := coefficientConnectingRightLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ
  let x₁ := coefficientConnectingLeftLift f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
  have h₂ : x₂ ≫ S.L₁.g = eK.hom ≫ S.v₀₁.τ₃ :=
    (coefficientConnectingRightLift_square f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ).trans
      (coefficientConnectingKernelChartIso_hom_comp
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).symm
  have hleft : x₁ ≫ S.L₂.f = x₂ ≫ S.v₁₂.τ₂ :=
    coefficientConnectingLeftLift_square f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ
  have hd := S.δ_eq eK.hom x₂ x₁ h₂ hleft
  calc
    eK.hom ≫ S.δ ≫ eC.hom = (eK.hom ≫ S.δ) ≫ eC.hom := (Category.assoc _ _ _).symm
    _ = (x₁ ≫ S.v₂₃.τ₁) ≫ eC.hom := congrArg (fun f => f ≫ eC.hom) hd
    _ = x₁ ≫ coefficientConnectingCokernelCoordinate
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ := by
      rw [Category.assoc, coefficientConnectingCokernelChartIso_comp_hom]
    _ = coefficientConnectingRawClassHom
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ :=
      coefficientConnectingLeftLift_cokernelCoordinate
        f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁ σ hσ

end LinearMap
