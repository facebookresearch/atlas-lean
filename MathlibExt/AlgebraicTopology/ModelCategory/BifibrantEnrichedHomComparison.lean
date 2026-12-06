/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ProjectedEnrichedHomChange

/-!
# Original R(QX) and the full chosen derived Hom comparison

The original trivial-cofibration r at QX earns cofibrancy of R(QX), and the
original R factory earns its fibrancy. The actual transformations r_Q and
R(q) compare the full bifibrant Hom with the same chosen Q/R Hom. Under
`HomClassCompatibility` (the fixed-object SM7 conditions), their weak inversion
and bifunctor localization give a natural isomorphism in the two homotopy-category
variables, retaining every original map.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.BifibrantEnrichedHomComparison

open CategoryTheory.Enriched.BivariantHomChange
open ChosenEnrichedHomLocalization

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type uC} [Category.{vC} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  (qc : CofibrantReplacementData (C := C))
  (rc : FibrantReplacementData (C := C))

/-- The original Q followed by the original R, on every object and morphism. -/
def bifibrant : C ⥤ C := qc.Q ⋙ rc.R

/-- Cofibrancy is earned from Q cofibrancy and the original r trivial cofibration. -/
theorem bifibrant_cofibrant (X : C) : IsCofibrant ((bifibrant qc rc).obj X) := by
  let : IsCofibrant ((𝟭 C).obj (qc.Q.obj X)) := qc.q_cofibrant X
  let : Cofibration (rc.r.app (qc.Q.obj X)) :=
    (cofibration_iff _).mpr (rc.r_trivialCofibration (qc.Q.obj X)).1
  exact isCofibrant_of_cofibration (X := (𝟭 C).obj (qc.Q.obj X))
    (Y := rc.R.obj (qc.Q.obj X)) (rc.r.app (qc.Q.obj X))

/-- Fibrancy is supplied by the unchanged original R factory. -/
theorem bifibrant_fibrant (X : C) : IsFibrant ((bifibrant qc rc).obj X) :=
  rc.r_fibrant (qc.Q.obj X)

/-- Both original replacement naturalities give weak preservation on all arrows. -/
theorem bifibrant_map_weak {X Y : C} (f : X ⟶ Y) (hf : weakEquivalences C f) :
    weakEquivalences C ((bifibrant qc rc).map f) :=
  rc.r_map_weak (qc.Q.map f) (qc.q_map_weak f hf)

/-- The original r at Q gives the natural map from Q to RQ. -/
def fromQ : qc.Q ⟶ bifibrant qc rc :=
  (Functor.rightUnitor qc.Q).inv ≫ whiskerLeft qc.Q rc.r

/-- The original R-image of q gives the natural map from RQ to R. -/
def toR : bifibrant qc rc ⟶ rc.R :=
  whiskerRight qc.q rc.R ≫ (Functor.leftUnitor rc.R).hom

/-- Every source component is precisely the original r at the chosen Q object. -/
theorem fromQ_app (X : C) : (fromQ qc rc).app X = rc.r.app (qc.Q.obj X) := by
  change 𝟙 (qc.Q.obj X) ≫ rc.r.app (qc.Q.obj X) = rc.r.app (qc.Q.obj X)
  exact Category.id_comp _

/-- Every target component is precisely the original R-image of the chosen q map. -/
theorem toR_app (X : C) : (toR qc rc).app X = rc.R.map (qc.q.app X) := by
  change rc.R.map (qc.q.app X) ≫ 𝟙 (rc.R.obj X) = rc.R.map (qc.q.app X)
  exact Category.comp_id _

/-- The two original maps retain the actual r naturality square with q. -/
theorem fromQ_toR (X : C) :
    (fromQ qc rc).app X ≫ (toR qc rc).app X = qc.q.app X ≫ rc.r.app X := by
  rw [fromQ_app, toR_app]
  have hId : (𝟭 C).map (qc.q.app X) = qc.q.app X := rfl
  have h := rc.r.naturality (qc.q.app X)
  rw [hId] at h
  exact h.symm

/-- The full bifibrant Hom retains the literal original RQ functor in both variables. -/
def raw : Cᵒᵖ ⥤ C ⥤ (weakEquivalences V).Localization :=
  functor (weakEquivalences V).Q (bifibrant qc rc) (bifibrant qc rc)

/-- The full q/r Hom comparison is constructed from the two earned weak maps. -/
def rawIso (h : HomClassCompatibility (V := V) (C := C)) :
    raw (V := V) qc rc ≅ ChosenEnrichedHomLocalization.raw qc rc :=
  ProjectedEnrichedHomChange.iso (fromQ qc rc) (toR qc rc) h
    (bifibrant_cofibrant qc rc) qc.q_cofibrant
    (bifibrant_fibrant qc rc) rc.r_fibrant
    (fun X => by rw [fromQ_app]; exact (rc.r_trivialCofibration (qc.Q.obj X)).2)
    (fun Y => by rw [toR_app]; exact rc.r_map_weak (qc.q.app Y) (qc.q_trivialFibration Y).2)

/-- The original full source and target maps are the comparison's actual components. -/
theorem rawIso_app (h : HomClassCompatibility (V := V) (C := C)) (X Y : C) :
    ((rawIso qc rc h).hom.app (op X)).app Y =
      (weakEquivalences V).Q.map
        (eHomWhiskerRight V (rc.r.app (qc.Q.obj X)) ((bifibrant qc rc).obj Y) ≫
          eHomWhiskerLeft V (qc.Q.obj X) (rc.R.map (qc.q.app Y))) := by
  change ((change (fromQ qc rc) (toR qc rc) (weakEquivalences V).Q).app (op X)).app Y = _
  rw [change_app]
  simp only [component, fromQ_app, toR_app]
  rfl

/-- Assume `HomClassCompatibility` (the fixed-object SM7 conditions).
The bifibrant mapping bifunctor `raw` inverts weak equivalences
in both variables. -/
theorem raw_inverts (h : HomClassCompatibility (V := V) (C := C)) :
    MorphismProperty.IsInvertedBy₂ (weakEquivalences C).op (weakEquivalences C)
      (raw (V := V) qc rc) := by
  intro X Y f hf
  let : IsCofibrant ((bifibrant qc rc).obj X.1.unop) := bifibrant_cofibrant qc rc X.1.unop
  let : IsCofibrant ((bifibrant qc rc).obj Y.1.unop) := bifibrant_cofibrant qc rc Y.1.unop
  let : IsFibrant ((bifibrant qc rc).obj X.2) := bifibrant_fibrant qc rc X.2
  let : IsFibrant ((bifibrant qc rc).obj Y.2) := bifibrant_fibrant qc rc Y.2
  let : WeakEquivalence ((bifibrant qc rc).map f.1.unop) :=
    (weakEquivalence_iff _).mpr (bifibrant_map_weak qc rc f.1.unop hf.1)
  let : WeakEquivalence ((bifibrant qc rc).map f.2) :=
    (weakEquivalence_iff _).mpr (bifibrant_map_weak qc rc f.2 hf.2)
  let : IsIso (((raw (V := V) qc rc).map f.1).app X.2) := by
    change IsIso ((weakEquivalences V).Q.map
      (eHomWhiskerRight V ((bifibrant qc rc).map f.1.unop) ((bifibrant qc rc).obj X.2)))
    exact Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
      (hom_source_weak h _ _)
  let : IsIso (((raw (V := V) qc rc).obj Y.1).map f.2) := by
    change IsIso ((weakEquivalences V).Q.map
      (eHomWhiskerLeft V ((bifibrant qc rc).obj Y.1.unop) ((bifibrant qc rc).map f.2)))
    exact Localization.inverts (weakEquivalences V).Q (weakEquivalences V) _
      (hom_target_weak h _ _)
  change IsIso (((raw (V := V) qc rc).map f.1).app X.2 ≫
    ((raw (V := V) qc rc).obj Y.1).map f.2)
  infer_instance

/-- The actual bifibrant Hom descent is constructed from its proved weak inversion. -/
@[implicit_reducible]
def derived (h : HomClassCompatibility (V := V) (C := C)) :
    (weakEquivalences C).Localizationᵒᵖ ⥤ (weakEquivalences C).Localization ⥤
      (weakEquivalences V).Localization :=
  Localization.lift₂ (raw (V := V) qc rc) (raw_inverts qc rc h)
    (weakEquivalences C).Q.op (weakEquivalences C).Q

instance (h : HomClassCompatibility (V := V) (C := C)) :
    Localization.Lifting₂ (weakEquivalences C).Q.op (weakEquivalences C).Q
      (weakEquivalences C).op (weakEquivalences C) (raw (V := V) qc rc) (derived qc rc h) := by
  dsimp only [derived]
  infer_instance

/-- The actual q/r comparison lifts through both localization variables. -/
def derivedIso (h : HomClassCompatibility (V := V) (C := C)) :
    derived qc rc h ≅ ChosenEnrichedHomLocalization.derived qc rc h :=
  Localization.lift₂NatIso (weakEquivalences C).Q.op (weakEquivalences C).Q
    (weakEquivalences C).op (weakEquivalences C)
    (raw (V := V) qc rc) (ChosenEnrichedHomLocalization.raw qc rc)
    (derived qc rc h) (ChosenEnrichedHomLocalization.derived qc rc h) (rawIso qc rc h)

end HomotopicalAlgebra.BifibrantEnrichedHomComparison
