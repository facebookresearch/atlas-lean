/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTailSpectralObject

/-!
# The actual decreasing product-tail complex diagram

This is the original tail at cutoff p, as a functor on the opposite integer
category. Its maps are the original monic tail maps and its structure maps
land in the same chosen product total. Reindexing p=-i is exactly the native
increasing integer diagram used by dualResolutionTailEIntFunctor. The
finite quotient is the same actual native spectral-object interval.
No new spectral sequence or model comparison is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite
open CategoryTheory.Abelian.SpectralObject

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
    (K : HomologicalComplex₂ Dᵒᵖ (.down ℤ) (.down ℤ)) [K.HasTotal (.down ℤ)]

/-- The original cutoff diagram, with precisely F(op p)=tail p. -/
def dualResolutionTailDecreasingFunctor : ℤᵒᵖ ⥤ CochainComplex D ℤ where
  obj p := K.dualResolutionTail (unop p)
  map {p q} f := K.dualResolutionTailMap (unop q) (unop p) (leOfHom f.unop)
  map_id p := K.dualResolutionTailMap_refl (unop p)
  map_comp {p q t} f g :=
    (K.dualResolutionTailMap_comp (unop t) (unop q) (unop p)
      (leOfHom g.unop) (leOfHom f.unop)).symm

@[simp]
theorem dualResolutionTailDecreasingFunctor_obj (p : ℤ) :
    K.dualResolutionTailDecreasingFunctor.obj (op p) = K.dualResolutionTail p := rfl

@[simp]
theorem dualResolutionTailDecreasingFunctor_map (p q : ℤ) (hpq : p ≤ q) :
    K.dualResolutionTailDecreasingFunctor.map (homOfLE hpq).op =
      K.dualResolutionTailMap p q hpq := rfl

instance dualResolutionTailDecreasingFunctor_map_mono {p q : ℤᵒᵖ} (f : p ⟶ q) :
    Mono (K.dualResolutionTailDecreasingFunctor.map f) := by
  dsimp only [dualResolutionTailDecreasingFunctor]
  infer_instance

/-- Its original maps into the chosen total are retained naturally. -/
def dualResolutionTailDecreasingInclusion : K.dualResolutionTailDecreasingFunctor ⟶
    (Functor.const ℤᵒᵖ).obj K.dualResolutionTotal where
  app p := K.dualResolutionTailInclusion (unop p)
  naturality p q f := by
    simpa only [dualResolutionTailDecreasingFunctor, Functor.const_obj_map, Category.comp_id] using
      K.dualResolutionTailMap_inclusion (unop q) (unop p) (leOfHom f.unop)

/-- The finite increasing index is the same physical cutoff under p=-i. -/
theorem dualResolutionTailDecreasingFunctor_neg_obj (i : ℤ) :
    K.dualResolutionTailDecreasingFunctor.obj (op (-i)) =
      K.dualResolutionTailFunctor.obj i := rfl

/-- The original decreasing quotient is the actual negative-index native interval. -/
def dualResolutionTailDecreasingIntervalIso (p q : ℤ) (hpq : p ≤ q) :
    cokernel (K.dualResolutionTailDecreasingFunctor.map (homOfLE hpq).op) ≅
      (intervalQuotientFunctor K.dualResolutionTailEIntFunctor).obj
        (mk₁ (homOfLE (show ((-q : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp <;> omega))) :=
  (K.dualResolutionTailIntervalComplexIso p q hpq).symm

end HomologicalComplex₂
