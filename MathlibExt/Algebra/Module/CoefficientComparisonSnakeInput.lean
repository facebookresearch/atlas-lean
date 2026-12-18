import MathlibExt.Algebra.Module.CoefficientComparisonULiftNaturality
import Mathlib.Algebra.Homology.ShortComplex.Limits
import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma

/-!
# Native snake input for the actual coefficient quotient sequence map

Take the two original readout squares and the actual coefficient-observation squares.
The fixed common carrier category is `ModuleCat.{max uH (max uA uA')} R`. Both original quotient
sequences are short exact, and their three actual lifted coefficient maps form a native
short-complex morphism `α`.

The zeroth and third rows below are the chosen categorical kernel and cokernel of that
actual morphism in `ShortComplex`. Native finite limits and colimits supply their universal
properties. The two original short exact sequences supply the middle row exactness and
endpoint epi/mono inputs. Thus the native snake connecting map and exact six-term sequence
are available without an assumed kernel row, cokernel row or comparison isomorphism.

Source: `ShortComplex.Limits` and the native `ShortComplex.SnakeInput` constructor.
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

/-- The native snake input is constructed from the actual common-carrier coefficient
sequence morphism and its categorical kernel/cokernel, with earned short-exact middle rows. -/
def coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH} :
    ShortComplex.SnakeInput (ModuleCat.{max uH (max uA uA')} R) := by
  let S₀ := coefficientComparisonShortComplexInCarrier.{uR, uA, uB, uC, max uH (max uA uA')}
    f₀ f₁ r hr
  let S₁ := coefficientComparisonShortComplexInCarrier.{uR, uA', uB', uC', max uH (max uA uA')}
    f₀' f₁' r' hr'
  let α := coefficientComparisonShortComplexMapCommon.{uR, uA, uA', uB, uB', uC, uC', uH}
    f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁
  have hs₀ : S₀.ShortExact := coefficientComparisonShortComplexInCarrier_shortExact f₀ f₁ r hr
  have hs₁ : S₁.ShortExact := coefficientComparisonShortComplexInCarrier_shortExact f₀' f₁' r' hr'
  exact {
    L₀ := kernel α
    L₁ := S₀
    L₂ := S₁
    L₃ := cokernel α
    v₀₁ := kernel.ι α
    v₁₂ := α
    v₂₃ := cokernel.π α
    w₀₂ := kernel.condition α
    w₁₃ := cokernel.condition α
    h₀ := kernelIsKernel α
    h₃ := cokernelIsCokernel α
    L₁_exact := hs₀.exact
    epi_L₁_g := hs₀.epi_g
    L₂_exact := hs₁.exact
    mono_L₂_f := hs₁.mono_f }

/-- The first middle row of the native input is the actual short exact original quotient
sequence in the fixed common carrier category. -/
theorem coefficientComparisonSnakeInput_L₁_shortExact :
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).L₁.ShortExact := by
  change (coefficientComparisonShortComplexInCarrier.{uR, uA, uB, uC, max uH (max uA uA')}
    f₀ f₁ r hr).ShortExact
  exact coefficientComparisonShortComplexInCarrier_shortExact f₀ f₁ r hr

/-- The second middle row is the actual short exact target quotient sequence, with
its original kernel inclusion and original projection. -/
theorem coefficientComparisonSnakeInput_L₂_shortExact :
    (coefficientComparisonSnakeInput.{uR, uA, uA', uB, uB', uC, uC', uH}
      f₀ f₁ r hr f₀' f₁' r' hr' τ β γ h₀ h₁).L₂.ShortExact := by
  change (coefficientComparisonShortComplexInCarrier.{uR, uA', uB', uC', max uH (max uA uA')}
    f₀' f₁' r' hr').ShortExact
  exact coefficientComparisonShortComplexInCarrier_shortExact f₀' f₁' r' hr'

end LinearMap
