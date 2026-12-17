/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.ResolutionProductTail
public import MathlibExt.CategoryTheory.Functor.IntegerCoconeEIntExtension
public import MathlibExt.Algebra.Homology.SpectralSequence.DecreasingCohomologicalCore
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

/-!
# The native spectral object of the actual resolution-product tails

The same chosen opposite-category total supplies the top endpoint. Every
finite index `i` retains the actual resolution tail with cutoff `-i`, and the
bottom endpoint is zero. The monic tail maps give the native quotient
spectral object and its integer cohomological spectral sequence starting at
page one. The full interval identifies with cohomology of the original total.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe u v

namespace HomologicalComplex₂

variable {D : Type u} [Category.{v} D] [Abelian D]
  (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
  [K.HasTotal (ComplexShape.down ℤ)]

/-- The actual tail diagram with its original total at `⊤` and zero at `⊥`. -/
def dualResolutionTailEIntFunctor : EInt ⥤ CochainComplex D ℤ :=
  Functor.integerCoconeEIntExtension K.dualResolutionTailFunctor K.dualResolutionTotal
    (fun i => K.dualResolutionTailInclusion (-i)) (by
      intro i j f
      exact K.dualResolutionTailMap_inclusion (-j) (-i)
        (by have h := leOfHom f; omega))

/-- Monicity is proved from the actual tail maps, including both endpoints. -/
theorem dualResolutionTailEIntFunctor_map_mono {i j : EInt} (f : i ⟶ j) :
    Mono (K.dualResolutionTailEIntFunctor.map f) :=
  Functor.integerCoconeEIntExtension_map_mono _ _ _ _
    (by intro i j f; infer_instance) (by intro i; infer_instance) f

/-- The same actual quotient spectral object is used at every page and interval. -/
def dualResolutionTailSpectralObject : SpectralObject D EInt :=
  ofMonicComplexDiagram K.dualResolutionTailEIntFunctor
    (fun f => K.dualResolutionTailEIntFunctor_map_mono f)

/-- The native integer spectral sequence of the actual resolution-product tails. -/
def dualResolutionTailSpectralSequence :
    SpectralSequence D (fun r ↦ ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 :=
  K.dualResolutionTailSpectralObject.spectralSequence coreE₁DecreasingCohomological

/-- The actual page-one interval is the quotient of the `p`th product tail
by its next tail, with the original integer endpoints. -/
abbrev dualResolutionTailIntervalComplex (p : ℤ) : CochainComplex D ℤ :=
  cokernel (K.dualResolutionTailEIntFunctor.map
    (homOfLE (show ((-p - 1 : ℤ) : EInt) ≤ ((-p : ℤ) : EInt) by simp)))

/-- The actual first page is cohomology of the actual adjacent tail quotient. -/
def dualResolutionTailSpectralSequenceE1IntervalIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).X (p, q) ≅
      (K.dualResolutionTailIntervalComplex p).homology (p + q) :=
  K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q)
    ((-p - 1 : ℤ) : EInt) ((-p : ℤ) : EInt) rfl rfl (p + q) rfl

/-- The full interval is the actual cohomology of the same chosen product total. -/
def dualResolutionTailSpectralObjectFullIso (n : ℤ) :
    ((K.dualResolutionTailSpectralObject).H n).obj
      (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
        K.dualResolutionTotal.homology n :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso
    (cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ)) (Y := K.dualResolutionTotal))

/-- The finite index `-a` of the actual tail diagram is the original
product-total tail with cutoff `a`, by the double-negative index equality. -/
def dualResolutionTailNegCutIso (a : ℤ) :
    K.dualResolutionTailEIntFunctor.obj ((-a : ℤ) : EInt) ≅ K.dualResolutionTail a := by
  change K.dualResolutionTail (-(-a)) ≅ K.dualResolutionTail a
  exact eqToIso (congrArg K.dualResolutionTail (neg_neg a))

/-- The negative-cut comparisons preserve the actual nested-tail maps. -/
@[reassoc]
theorem dualResolutionTailNegCutIso_map (a b : ℤ) (hab : a ≤ b) :
    K.dualResolutionTailEIntFunctor.map
        (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega)) ≫
      (K.dualResolutionTailNegCutIso a).hom =
    (K.dualResolutionTailNegCutIso b).hom ≫ K.dualResolutionTailMap a b hab := by
  dsimp only [dualResolutionTailEIntFunctor]
  rw [Functor.integerCoconeEIntExtension_map_coe]
  dsimp only [dualResolutionTailFunctor, dualResolutionTailNegCutIso]
  have transport {a₁ a₂ b₁ b₂ : ℤ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
      (ha : a₁ = a₂) (hb : b₁ = b₂) :
      K.dualResolutionTailMap a₁ b₁ h₁ ≫ (eqToIso (congrArg K.dualResolutionTail ha)).hom =
        (eqToIso (congrArg K.dualResolutionTail hb)).hom ≫ K.dualResolutionTailMap a₂ b₂ h₂ := by
    subst a₂
    subst b₂
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, Category.id_comp]
  exact transport (by omega) hab (neg_neg a) (neg_neg b)

/-- The native quotient at the actual negative interval is the
cokernel of the original product-tail inclusion with the positive cuts. -/
def dualResolutionTailIntervalComplexIso (a b : ℤ) (hab : a ≤ b) :
    (intervalQuotientFunctor K.dualResolutionTailEIntFunctor).obj
        (mk₁ (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))) ≅
      cokernel (K.dualResolutionTailMap a b hab) :=
  cokernel.mapIso _ (K.dualResolutionTailMap a b hab)
    (K.dualResolutionTailNegCutIso b) (K.dualResolutionTailNegCutIso a)
    (K.dualResolutionTailNegCutIso_map a b hab)

/-- The interval comparison retains the actual quotient projection
from the original upper product-total tail. -/
@[reassoc]
theorem dualResolutionTailIntervalComplexIso_π (a b : ℤ) (hab : a ≤ b) :
    cokernel.π (K.dualResolutionTailEIntFunctor.map
        (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))) ≫
        (K.dualResolutionTailIntervalComplexIso a b hab).hom =
      (K.dualResolutionTailNegCutIso a).hom ≫ cokernel.π (K.dualResolutionTailMap a b hab) := by
  simp only [dualResolutionTailIntervalComplexIso, cokernel.mapIso_hom,
    cokernel.map, cokernel.π_desc]

/-- Projection between two finite quotients of the same original tail,
induced by the actual inclusion between their lower tails. -/
def dualResolutionTailIntervalProjection (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    cokernel (K.dualResolutionTailMap a c (hab.trans hbc)) ⟶
      cokernel (K.dualResolutionTailMap a b hab) :=
  cokernel.map (K.dualResolutionTailMap a c (hab.trans hbc))
    (K.dualResolutionTailMap a b hab) (K.dualResolutionTailMap b c hbc) (𝟙 _) (by
      rw [Category.comp_id]
      exact (K.dualResolutionTailMap_comp a b c hab hbc).symm)

/-- The physical finite-quotient projection preserves the quotient of
the original upper tail. -/
@[reassoc]
theorem dualResolutionTailIntervalProjection_π (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    cokernel.π (K.dualResolutionTailMap a c (hab.trans hbc)) ≫
        K.dualResolutionTailIntervalProjection a b c hab hbc =
      cokernel.π (K.dualResolutionTailMap a b hab) := by
  simp only [dualResolutionTailIntervalProjection, cokernel.map, cokernel.π_desc,
    Category.id_comp]

/-- The native interval map and the physical finite-quotient projection
are the same maps under the two actual cokernel comparisons. -/
@[reassoc]
theorem dualResolutionTailIntervalComplexIso_projection
    (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (intervalQuotientFunctor K.dualResolutionTailEIntFunctor).map
        (twoδ₁Toδ₀
          (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-b : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))
          (Subsingleton.elim _ _)) ≫
        (K.dualResolutionTailIntervalComplexIso a b hab).hom =
      (K.dualResolutionTailIntervalComplexIso a c (hab.trans hbc)).hom ≫
        K.dualResolutionTailIntervalProjection a b c hab hbc := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailEIntFunctor.map
    (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))))).1
  rw [← Category.assoc, intervalQuotientFunctor_π_map]
  simp only [twoδ₁Toδ₀_app_one, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [dualResolutionTailIntervalComplexIso_π,
    ← Category.assoc, dualResolutionTailIntervalComplexIso_π,
    Category.assoc, dualResolutionTailIntervalProjection_π]

/-- Interval cohomology agrees with cohomology of the original physical
product-tail quotient under the actual cokernel comparison. -/
def dualResolutionTailIntervalHomologyIso (a b n : ℤ) (hab : a ≤ b) :
    (K.dualResolutionTailSpectralObject.H n).obj
        (mk₁ (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))) ≅
      (cokernel (K.dualResolutionTailMap a b hab)).homology n :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso
    (K.dualResolutionTailIntervalComplexIso a b hab)

/-- The actual first page, expressed in cohomology of the original
physical adjacent-tail quotient, with its literal cutoff comparison retained. -/
def dualResolutionTailSpectralSequenceE1PhysicalIso (p q : ℤ) :
    ((K.dualResolutionTailSpectralSequence).page 1).X (p, q) ≅
      (cokernel (K.dualResolutionTailMap p (p + 1) (by omega))).homology (p + q) :=
  K.dualResolutionTailSpectralObject.spectralSequenceFirstPageXIso
    coreE₁DecreasingCohomological (p, q)
    ((-(p + 1) : ℤ) : EInt) ((-p : ℤ) : EInt)
    (by congr 1 <;> omega) rfl (p + q) rfl ≪≫
      K.dualResolutionTailIntervalHomologyIso p (p + 1) (p + q) (by omega)

/-- The finite-quotient projection square also commutes on cohomology,
with the original native interval map and the original physical chain map. -/
@[reassoc]
theorem dualResolutionTailIntervalHomologyIso_projection
    (a b c n : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (K.dualResolutionTailSpectralObject.H n).map
        (twoδ₁Toδ₀
          (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-b : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-b : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))
          (homOfLE (show ((-c : ℤ) : EInt) ≤ ((-a : ℤ) : EInt) by simp <;> omega))
          (Subsingleton.elim _ _)) ≫
        (K.dualResolutionTailIntervalHomologyIso a b n hab).hom =
      (K.dualResolutionTailIntervalHomologyIso a c n (hab.trans hbc)).hom ≫
        HomologicalComplex.homologyMap (K.dualResolutionTailIntervalProjection a b c hab hbc) n := by
  change (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _ ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _ =
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _ ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _
  rw [← Functor.map_comp, dualResolutionTailIntervalComplexIso_projection, Functor.map_comp]

/-- The actual finite-to-top map is the original tail inclusion under
the negative-cut comparison. -/
@[reassoc]
theorem dualResolutionTailNegCutIso_toTotal (a : ℤ) :
    K.dualResolutionTailEIntFunctor.map
        (homOfLE (show ((-a : ℤ) : EInt) ≤ ⊤ from le_top)) =
      (K.dualResolutionTailNegCutIso a).hom ≫ K.dualResolutionTailInclusion a := by
  dsimp only [dualResolutionTailEIntFunctor]
  rw [Functor.integerCoconeEIntExtension_map_toTop]
  dsimp only [dualResolutionTailNegCutIso]
  have transport {a₁ a₂ : ℤ} (h : a₁ = a₂) :
      K.dualResolutionTailInclusion a₁ =
        (eqToIso (congrArg K.dualResolutionTail h)).hom ≫ K.dualResolutionTailInclusion a₂ := by
    subst a₂
    simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact transport (neg_neg a)

/-- The bottom-to-finite interval is the actual product-total tail;
the quotient is the cokernel of the zero map from the zero endpoint. -/
def dualResolutionTailBottomIntervalComplexIso (a : ℤ) :
    (intervalQuotientFunctor K.dualResolutionTailEIntFunctor).obj
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ((-a : ℤ) : EInt) from bot_le))) ≅
      K.dualResolutionTail a := by
  change cokernel (0 : (0 : CochainComplex D ℤ) ⟶
    K.dualResolutionTailEIntFunctor.obj ((-a : ℤ) : EInt)) ≅ _
  exact cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ))
    (Y := K.dualResolutionTailEIntFunctor.obj ((-a : ℤ) : EInt)) ≪≫ K.dualResolutionTailNegCutIso a

/-- The bottom-interval comparison retains the original quotient
projection followed by the actual negative-cut tail comparison. -/
@[reassoc]
theorem dualResolutionTailBottomIntervalComplexIso_π (a : ℤ) :
    cokernel.π (K.dualResolutionTailEIntFunctor.map
        (homOfLE (show (⊥ : EInt) ≤ ((-a : ℤ) : EInt) from bot_le))) ≫
        (K.dualResolutionTailBottomIntervalComplexIso a).hom =
      (K.dualResolutionTailNegCutIso a).hom := by
  simp only [dualResolutionTailBottomIntervalComplexIso, Iso.trans_hom,
    cokernelZeroIsoTarget_hom, ← Category.assoc, cokernel.π_desc, Category.id_comp]

/-- The full native quotient is the original chosen product total. -/
def dualResolutionFullIntervalComplexIso :
    (intervalQuotientFunctor K.dualResolutionTailEIntFunctor).obj
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≅
      K.dualResolutionTotal :=
  cokernelZeroIsoTarget (X := (0 : CochainComplex D ℤ)) (Y := K.dualResolutionTotal)

/-- The full-interval comparison retains the actual quotient
projection from the original chosen total. -/
@[reassoc]
theorem dualResolutionFullIntervalComplexIso_π :
    cokernel.π (K.dualResolutionTailEIntFunctor.map
        (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        K.dualResolutionFullIntervalComplexIso.hom = 𝟙 K.dualResolutionTotal := by
  simp only [dualResolutionFullIntervalComplexIso, cokernelZeroIsoTarget_hom,
    cokernel.π_desc]

/-- The native bottom-to-finite interval map into the full interval
is the original physical tail inclusion under both actual quotient comparisons. -/
@[reassoc]
theorem dualResolutionTailBottomIntervalComplexIso_toTotal (a : ℤ) :
    (intervalQuotientFunctor K.dualResolutionTailEIntFunctor).map
        (homMk₁ (𝟙 (⊥ : EInt))
          (homOfLE (show ((-a : ℤ) : EInt) ≤ ⊤ from le_top)) (by cat_disch)) ≫
        K.dualResolutionFullIntervalComplexIso.hom =
      (K.dualResolutionTailBottomIntervalComplexIso a).hom ≫ K.dualResolutionTailInclusion a := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailEIntFunctor.map
    (homOfLE (show (⊥ : EInt) ≤ ((-a : ℤ) : EInt) from bot_le))))).1
  rw [← Category.assoc, intervalQuotientFunctor_π_map]
  simp only [homMk₁, homMk, ComposableArrows.app', Category.assoc]
  rw [dualResolutionFullIntervalComplexIso_π, Category.comp_id,
    ← Category.assoc, dualResolutionTailBottomIntervalComplexIso_π,
    dualResolutionTailNegCutIso_toTotal]

/-- The bottom-to-finite interval cohomology is cohomology of the
actual original product-total tail. -/
def dualResolutionTailBottomIntervalHomologyIso (a n : ℤ) :
    (K.dualResolutionTailSpectralObject.H n).obj
        (mk₁ (homOfLE (show (⊥ : EInt) ≤ ((-a : ℤ) : EInt) from bot_le))) ≅
      (K.dualResolutionTail a).homology n :=
  (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).mapIso
    (K.dualResolutionTailBottomIntervalComplexIso a)

/-- Both actual cohomology-image maps commute with the same full
interval comparison and the original physical tail inclusion. -/
@[reassoc]
theorem dualResolutionTailBottomIntervalHomologyIso_toTotal (a n : ℤ) :
    (K.dualResolutionTailSpectralObject.H n).map
        (homMk₁ (𝟙 (⊥ : EInt))
          (homOfLE (show ((-a : ℤ) : EInt) ≤ ⊤ from le_top)) (by cat_disch)) ≫
        (K.dualResolutionTailSpectralObjectFullIso n).hom =
      (K.dualResolutionTailBottomIntervalHomologyIso a n).hom ≫
        HomologicalComplex.homologyMap (K.dualResolutionTailInclusion a) n := by
  change (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _ ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _ =
    (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _ ≫
      (HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n).map _
  rw [← Functor.map_comp, dualResolutionTailBottomIntervalComplexIso_toTotal, Functor.map_comp]

end HomologicalComplex₂
