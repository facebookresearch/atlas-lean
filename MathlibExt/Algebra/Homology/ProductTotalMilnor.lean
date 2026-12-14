/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalNatPrefixRoos
public import MathlibExt.Algebra.Homology.SequentialMilnor
public import MathlibExt.Algebra.Homology.ProductTotalPhantomTail

/-!
# Milnor and the phantom kernel of the original product total

Exact countable products and the actual natural-prefix transition sections give
the Milnor sequence with the same original total homology as its middle term.
Initial depth restriction identifies the right limit with the original integer
prefix-homology limit. Its right arrow is the original homology comparison, and
its left lim-one term is canonically the phantom kernel.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))

attribute [local instance] HomologicalComplex.complexCountableProductsForRoos

local notation "K" => (M.total (.down ℤ)).unop
local notation "T" => productTotalNatPrefixFunctor M hneg
local notation "H" n => HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ).symm n

/-- The native sequential kernel cone supplies the named stage-homology limit. -/
local instance productTotalNatPrefixHomology_hasLimit (n : ℤ) : HasLimit (T ⋙ H n) :=
  HasLimit.mk ⟨sequentialKernelCone (T ⋙ H n), sequentialKernelConeIsLimit (T ⋙ H n)⟩

/-- Initial natural-depth restriction earns the original integer-prefix homology limit. -/
local instance productTotalIntPrefixHomology_hasLimit (n : ℤ) :
    HasLimit (productTotalPrefixHomologyFunctor M hneg n) := by
  letI : HasLimit (nonnegativePrefixEmbedding ⋙ productTotalPrefixHomologyFunctor M hneg n) :=
    productTotalNatPrefixHomology_hasLimit M hneg n
  exact Functor.Initial.hasLimit_of_comp
    (G := productTotalPrefixHomologyFunctor M hneg n) nonnegativePrefixEmbedding

/-- The ordinary initial-functor comparison retains the original homology depth diagram. -/
def productTotalPrefixHomologyNatToIntIso (n : ℤ) :
    limit (T ⋙ H n) ≅ limit (productTotalPrefixHomologyFunctor M hneg n) :=
  Functor.Initial.limitIso nonnegativePrefixEmbedding
    (productTotalPrefixHomologyFunctor M hneg n)

/-- The inverse depth comparison preserves every original natural-stage projection. -/
@[reassoc (attr := simp)]
theorem productTotalPrefixHomologyNatToIntIso_inv_π (n : ℤ) (m : ℕ) :
    (productTotalPrefixHomologyNatToIntIso M hneg n).inv ≫ limit.π (T ⋙ H n) (op m) =
      limit.π (productTotalPrefixHomologyFunctor M hneg n)
        (nonnegativePrefixEmbedding.obj (op m)) := by
  change limit.pre (productTotalPrefixHomologyFunctor M hneg n) nonnegativePrefixEmbedding ≫
      limit.π (nonnegativePrefixEmbedding ⋙ productTotalPrefixHomologyFunctor M hneg n) (op m) = _
  exact limit.pre_π _ _ _

section ExactProducts

variable [HasExactLimitsOfShape (Discrete ℕ) C]

local notation "s" => productTotalNatPrefixSection M hneg
local notation "hs" => productTotalNatPrefixSection_transition M hneg
local notation "R" n => HomologicalComplex.sequentialMilnorShortComplex T s hs n

/-- Homology of the actual complex-limit chart gives the same original middle object. -/
def productTotalMilnorMiddleIso (n : ℤ) : (limit T).homology n ≅ K.homology n :=
  (H n).mapIso (productTotalNatPrefixLimitIso M hneg)

/-- The constructed native Milnor maps have original total homology in the middle. -/
def productTotalMilnorShortComplex (n : ℤ) : ShortComplex C :=
  ShortComplex.mk ((R n).f ≫ (productTotalMilnorMiddleIso M hneg n).hom)
    ((productTotalMilnorMiddleIso M hneg n).inv ≫ (R n).g ≫
      (productTotalPrefixHomologyNatToIntIso M hneg n).hom) (by
    calc
      ((R n).f ≫ (productTotalMilnorMiddleIso M hneg n).hom) ≫
          ((productTotalMilnorMiddleIso M hneg n).inv ≫ (R n).g ≫
            (productTotalPrefixHomologyNatToIntIso M hneg n).hom) =
          ((R n).f ≫ (R n).g) ≫ (productTotalPrefixHomologyNatToIntIso M hneg n).hom := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = 0 := by rw [(R n).zero, zero_comp])

/-- The first term is the concrete lim-one of original natural-prefix homology. -/
@[simp]
theorem productTotalMilnorShortComplex_X₁ (n : ℤ) :
    (productTotalMilnorShortComplex M hneg n).X₁ = sequentialLimOne (T ⋙ H (n - 1)) := rfl

/-- The middle term is homology of the same original chosen total. -/
@[simp]
theorem productTotalMilnorShortComplex_X₂ (n : ℤ) :
    (productTotalMilnorShortComplex M hneg n).X₂ = K.homology n := rfl

/-- The last term is the original integer-prefix homology limit. -/
@[simp]
theorem productTotalMilnorShortComplex_X₃ (n : ℤ) :
    (productTotalMilnorShortComplex M hneg n).X₃ =
      limit (productTotalPrefixHomologyFunctor M hneg n) := rfl

/-- The actual endpoint and middle charts transport the native Milnor short complex. -/
def productTotalMilnorShortComplexIso (n : ℤ) :
    R n ≅ productTotalMilnorShortComplex M hneg n :=
  ShortComplex.isoMk (Iso.refl _) (productTotalMilnorMiddleIso M hneg n)
    (productTotalPrefixHomologyNatToIntIso M hneg n)
    (by simp only [productTotalMilnorShortComplex, Iso.refl_hom, Category.id_comp])
    (by simp only [productTotalMilnorShortComplex, Category.assoc, Iso.hom_inv_id_assoc])

/-- The actual original product total has its Milnor short exact sequence. -/
theorem productTotalMilnorShortComplex_shortExact (n : ℤ) :
    (productTotalMilnorShortComplex M hneg n).ShortExact :=
  ShortComplex.shortExact_of_iso (productTotalMilnorShortComplexIso M hneg n)
    (HomologicalComplex.sequentialMilnorShortComplex_shortExact T s hs n)

/-- The actual left projection retains the original positive Roos connecting map. -/
@[reassoc]
theorem productTotalMilnorShortComplex_π_f (n : ℤ) :
    sequentialLimOneπ (T ⋙ H (n - 1)) ≫ (productTotalMilnorShortComplex M hneg n).f =
      (HomologicalComplex.sequentialProductHomologyIso T (n - 1)).inv ≫
        (productTotalNatPrefixRoosShortExact M hneg).δ (n - 1) n
          (by change n - 1 + 1 = n; omega) ≫ (productTotalMilnorMiddleIso M hneg n).hom := by
  change sequentialLimOneπ (T ⋙ H (n - 1)) ≫ (R n).f ≫
      (productTotalMilnorMiddleIso M hneg n).hom = _
  rw [← Category.assoc, HomologicalComplex.sequentialMilnorShortComplex_π_f, Category.assoc]

/-- The actual right arrow reads the original natural-prefix projection on homology. -/
@[reassoc]
theorem productTotalMilnorShortComplex_g_natProjection (n : ℤ) (m : ℕ) :
    (productTotalMilnorShortComplex M hneg n).g ≫
        (productTotalPrefixHomologyNatToIntIso M hneg n).inv ≫
          limit.π (T ⋙ H n) (op m) =
      HomologicalComplex.homologyMap (productTotalPrefixProjection M hneg m) n := by
  change ((productTotalMilnorMiddleIso M hneg n).inv ≫ (R n).g ≫
      (productTotalPrefixHomologyNatToIntIso M hneg n).hom) ≫
      (productTotalPrefixHomologyNatToIntIso M hneg n).inv ≫ limit.π (T ⋙ H n) (op m) = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [HomologicalComplex.sequentialMilnorShortComplex_g_π T s hs n m]
  change HomologicalComplex.homologyMap (productTotalNatPrefixLimitIso M hneg).inv n ≫
      HomologicalComplex.homologyMap (limit.π T (op m)) n = _
  rw [← HomologicalComplex.homologyMap_comp, productTotalNatPrefixLimitIso_inv_projection]

/-- The actual right Milnor arrow equals the original prefix-homology comparison. -/
theorem productTotalMilnorShortComplex_g_eq_comparison (n : ℤ) :
    (productTotalMilnorShortComplex M hneg n).g =
      productTotalPrefixHomologyComparison M hneg n := by
  apply (cancel_mono (productTotalPrefixHomologyNatToIntIso M hneg n).inv).1
  apply limit.hom_ext
  rintro ⟨m⟩
  rw [Category.assoc, productTotalMilnorShortComplex_g_natProjection]
  rw [Category.assoc, productTotalPrefixHomologyNatToIntIso_inv_π,
    productTotalPrefixHomologyComparison_π]

/-- Every original integer prefix projection is retained by the actual right Milnor map. -/
@[reassoc (attr := simp)]
theorem productTotalMilnorShortComplex_g_π (n : ℤ) (p : OrderDual ℤ) :
    (productTotalMilnorShortComplex M hneg n).g ≫
        limit.π (productTotalPrefixHomologyFunctor M hneg n) p =
      HomologicalComplex.homologyMap
        (productTotalPrefixProjection M hneg (p : ℤ).toNat) n := by
  rw [productTotalMilnorShortComplex_g_eq_comparison, productTotalPrefixHomologyComparison_π]

/-- The actual left Milnor map is a kernel fork of the original comparison. -/
def productTotalMilnorPhantomFork (n : ℤ) :
    KernelFork (productTotalPrefixHomologyComparison M hneg n) :=
  KernelFork.ofι (productTotalMilnorShortComplex M hneg n).f (by
    rw [← productTotalMilnorShortComplex_g_eq_comparison]
    exact (productTotalMilnorShortComplex M hneg n).zero)

/-- Native short exactness supplies the limiting original phantom kernel fork. -/
def productTotalMilnorPhantomForkIsLimit (n : ℤ) :
    IsLimit (productTotalMilnorPhantomFork M hneg n) := by
  letI : Mono (productTotalMilnorShortComplex M hneg n).f :=
    (productTotalMilnorShortComplex_shortExact M hneg n).mono_f
  simpa only [productTotalMilnorPhantomFork, productTotalMilnorShortComplex_g_eq_comparison] using
    (productTotalMilnorShortComplex_shortExact M hneg n).exact.fIsKernel

/-- The actual original phantom kernel is the concrete lim-one of natural prefix homology. -/
def productTotalMilnorPhantomIso (n : ℤ) :
    sequentialLimOne (T ⋙ H (n - 1)) ≅ kernel (productTotalPrefixHomologyComparison M hneg n) :=
  IsLimit.conePointUniqueUpToIso (productTotalMilnorPhantomForkIsLimit M hneg n)
    (kernelIsKernel (productTotalPrefixHomologyComparison M hneg n))

/-- The phantom comparison retains the original left Milnor injection. -/
@[reassoc (attr := simp)]
theorem productTotalMilnorPhantomIso_hom_ι (n : ℤ) :
    (productTotalMilnorPhantomIso M hneg n).hom ≫
        kernel.ι (productTotalPrefixHomologyComparison M hneg n) =
      (productTotalMilnorShortComplex M hneg n).f :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

end ExactProducts

end HomologicalComplex₂
