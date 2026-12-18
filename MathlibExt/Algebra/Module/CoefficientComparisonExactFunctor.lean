import MathlibExt.Algebra.Module.CoefficientComparisonShortExact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Actual exact-functor images of original coefficient quotient sequences

Use an arbitrary ring and the original readout square \(r f_0=f_1\). Its short exact
coefficient quotient sequence has already been earned from original elements. Let `D`
be an independently sized abelian category, and let the actual functor `F` preserve zero
morphisms, finite limits and finite colimits.

The native short-exact image theorem gives the actual mapped sequence. Its original
mapped left and right objects are the kernel and cokernel of the mapped projection and
inclusion, by their native short-exact universal properties. Canonical limit/colimit
uniqueness supplies comparison isomorphisms without an expected-model premise.

Source: native `ShortExact.map_of_exact`, `fIsKernel`, `gIsCokernel` and uniqueness of
limits/colimits. The nonflat tensor client does not satisfy these preservation hypotheses.
-/

noncomputable section

namespace LinearMap

open CategoryTheory CategoryTheory.Limits

universe uR uA uB uC uD vD

variable {R : Type uR} [Ring R]
  {A : Type uA} [AddCommGroup A] [Module R A]
  {B : Type uB} [AddCommGroup B] [Module R B]
  {C : Type uC} [AddCommGroup C] [Module R C]
  (f₀ : A →ₗ[R] B) (f₁ : A →ₗ[R] C) (r : B →ₗ[R] C) (h : r.comp f₀ = f₁)
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : ModuleCat.{uA} R ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

local notation "S" => (coefficientComparisonShortComplex f₀ f₁ r h)

/-- The actual exact-functor image of the original coefficient quotient sequence is
short exact under the stated native preservation conditions. -/
theorem coefficientComparisonExactFunctor_shortExact : (S.map F).ShortExact :=
  (coefficientComparisonShortComplex_shortExact f₀ f₁ r h).map_of_exact F

/-- The mapped original lost-class object is the actual categorical kernel of the
mapped projection, with its original mapped inclusion. -/
def coefficientComparisonExactFunctor_kernelLimit :
    IsLimit (KernelFork.ofι (S.map F).f (S.map F).zero) :=
  (coefficientComparisonExactFunctor_shortExact f₀ f₁ r h F).fIsKernel

/-- The mapped original second quotient is the actual categorical cokernel of the
mapped lost-class inclusion, with its original mapped projection. -/
def coefficientComparisonExactFunctor_cokernelColimit :
    IsColimit (CokernelCofork.ofπ (S.map F).g (S.map F).zero) :=
  (coefficientComparisonExactFunctor_shortExact f₀ f₁ r h F).gIsCokernel

/-- The kernel comparison for the actual exact-functor image is earned by uniqueness
of the two original kernel cones. -/
def coefficientComparisonExactFunctor_kernelIso :
    F.obj S.X₁ ≅ kernel (F.map S.g) :=
  (coefficientComparisonExactFunctor_kernelLimit f₀ f₁ r h F).conePointUniqueUpToIso
    (kernelIsKernel (F.map S.g))

/-- The cokernel comparison for the actual exact-functor image is earned by uniqueness
of the two original cokernel cocones. -/
def coefficientComparisonExactFunctor_cokernelIso :
    F.obj S.X₃ ≅ cokernel (F.map S.f) :=
  (coefficientComparisonExactFunctor_cokernelColimit f₀ f₁ r h F).coconePointUniqueUpToIso
    (cokernelIsCokernel (F.map S.f))

end LinearMap
