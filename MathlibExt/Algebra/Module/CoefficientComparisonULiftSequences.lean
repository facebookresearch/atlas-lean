import MathlibExt.Algebra.Module.CoefficientComparisonNaturality
import Mathlib.Algebra.Module.ULift

/-!
# Native coefficient sequences in a common carrier universe

The original observations retain their independent carrier universes. To compare native
short complexes categorically, lift all sequence terms to one specified height `uH` using
the actual `ULift.moduleEquiv` down/up maps. Native `ModuleCat.shortComplexOfConj` gives
the same original kernel-subtype and quotient projection after this coordinate change.

For two raw coefficient universes, one may take the single common height
\(\max(u_A,u_{A'})\); it is fixed for the whole diagram, rather than changed on composition.
The native short exactness theorem transports the actual original sequence using its
earned element exactness, injectivity and surjectivity.

Source: native `ULift.moduleEquiv` and `ModuleCat.shortComplexOfConj_shortExact`.
-/

noncomputable section

namespace LinearMap

open CategoryTheory

universe uR uA uB uC uH

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)

local notation "π" => (coefficientComparisonProjection f₀ f₁ r h)

/-- The original quotient sequence lifted to the specified common carrier height,
using the canonical down/up linear equivalences on all three actual terms. -/
def coefficientComparisonShortComplexInCarrier.{uR, uA, uB, uC, uH} :
    ShortComplex (ModuleCat.{max uA uH} R) :=
  ModuleCat.shortComplexOfConj
    (ULift.moduleEquiv : ULift.{uH} π.ker ≃ₗ[R] π.ker)
    (ULift.moduleEquiv : ULift.{uH} (A ⧸ f₀.ker) ≃ₗ[R] (A ⧸ f₀.ker))
    (ULift.moduleEquiv : ULift.{uH} (A ⧸ f₁.ker) ≃ₗ[R] (A ⧸ f₁.ker))
    π.ker.subtype π (by ext a; exact a.property)

/-- The common-carrier left map has the original literal kernel inclusion as its
down readout. Source: the canonical `ULift.moduleEquiv` components. -/
theorem coefficientComparisonShortComplexInCarrier_f_down (a : ULift.{uH} π.ker) :
    ((coefficientComparisonShortComplexInCarrier f₀ f₁ r h).f a).down = a.down.val := rfl

/-- The common-carrier right map has the original quotient projection as its down
readout, preserving the original coefficient representative. -/
theorem coefficientComparisonShortComplexInCarrier_g_down (a : ULift.{uH} (A ⧸ f₀.ker)) :
    ((coefficientComparisonShortComplexInCarrier f₀ f₁ r h).g a).down = π a.down := rfl

/-- The original short exact sequence remains short exact in the fixed common carrier
category. The original exactness and both endpoint properties supply all native inputs. -/
theorem coefficientComparisonShortComplexInCarrier_shortExact :
    (coefficientComparisonShortComplexInCarrier f₀ f₁ r h :
      ShortComplex (ModuleCat.{max uA uH} R)).ShortExact := by
  have he : Function.Exact π.ker.subtype π :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
      (coefficientComparisonShortComplex f₀ f₁ r h)).1
        (coefficientComparisonShortComplex_exact f₀ f₁ r h)
  simpa [coefficientComparisonShortComplexInCarrier] using
    (ModuleCat.shortComplexOfConj_shortExact
      (ULift.moduleEquiv : ULift.{uH} π.ker ≃ₗ[R] π.ker)
      (ULift.moduleEquiv : ULift.{uH} (A ⧸ f₀.ker) ≃ₗ[R] (A ⧸ f₀.ker))
      (ULift.moduleEquiv : ULift.{uH} (A ⧸ f₁.ker) ≃ₗ[R] (A ⧸ f₁.ker))
      π.ker.subtype π he Subtype.val_injective
      (coefficientComparisonProjection_surjective f₀ f₁ r h))

end LinearMap
