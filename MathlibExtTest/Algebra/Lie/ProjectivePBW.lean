/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Lie.UniversalEnveloping.PBW.Projective

/-!
# Literal clients of intrinsic and projective PBW

The canonical graded multiplication and comparison accept arbitrary Lie
algebras. Only their bijectivity requires the original module's projectivity.
The scalar, source-Lie, and target-Lie carrier universes are independent.
-/

noncomputable section

universe u v w

namespace ProjectivePBWTest

variable (R : Type u) [CommRing R]
  (L : Type v) [LieRing L] [LieAlgebra R L]
  {L' : Type w} [LieRing L'] [LieAlgebra R L']

/-- No projectivity hypothesis is needed to form the original graded algebra. -/
def originalCanonicalComparison : SymmetricAlgebra R L →ₐ[R]
    UniversalEnvelopingAlgebra.AssociatedGraded R L :=
  UniversalEnvelopingAlgebra.symmetricComparison R L

theorem originalSymbolProduct (n m : ℕ)
    (a : UniversalEnvelopingAlgebra.degreeFiltration R L n)
    (b : UniversalEnvelopingAlgebra.degreeFiltration R L m) :
    UniversalEnvelopingAlgebra.associatedGradedSymbol R L n a *
        UniversalEnvelopingAlgebra.associatedGradedSymbol R L m b =
      UniversalEnvelopingAlgebra.associatedGradedSymbol R L (n + m)
        ⟨a.val * b.val, UniversalEnvelopingAlgebra.mul_mem_degreeFiltration R L
          a.property b.property⟩ :=
  UniversalEnvelopingAlgebra.associatedGradedSymbol_mul R L n m a b

def originalLieMap (f : L →ₗ⁅R⁆ L') :
    UniversalEnvelopingAlgebra.AssociatedGraded R L →ₐ[R]
      UniversalEnvelopingAlgebra.AssociatedGraded R L' :=
  UniversalEnvelopingAlgebra.associatedGradedMap R f

theorem originalComparisonNaturality (f : L →ₗ⁅R⁆ L') :
    (originalLieMap R L f).comp (originalCanonicalComparison R L) =
      (originalCanonicalComparison R L').comp
        (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R L').comp f.toLinearMap)) :=
  UniversalEnvelopingAlgebra.symmetricComparison_naturality R f

variable [Module.Projective R L]

def originalProjectivePBW : SymmetricAlgebra R L ≃ₐ[R]
    UniversalEnvelopingAlgebra.AssociatedGraded R L :=
  UniversalEnvelopingAlgebra.symmetricPBWEquivOfProjective R L

theorem originalProjectivePBW_isCanonical :
    (originalProjectivePBW R L).toAlgHom = originalCanonicalComparison R L := rfl

theorem originalProjectiveUEAInjection :
    Function.Injective (UniversalEnvelopingAlgebra.ι R (L := L)) :=
  UniversalEnvelopingAlgebra.ι_injective_of_projective R L

theorem genuineFreeLieRetract :
    (LieAlgebra.projectiveCoverProjection R L).comp
        (LieAlgebra.projectiveCoverInclusion R L) = LieHom.id :=
  LieAlgebra.projectiveCoverProjection_comp_inclusion R L

end ProjectivePBWTest
