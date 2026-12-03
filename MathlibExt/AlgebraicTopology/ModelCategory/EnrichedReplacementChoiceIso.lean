/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.ModelCategory.ProjectedEnrichedHomChange

/-!
# Full enriched Hom invariance under the original separate replacement choices

The original q maps compare Q₂Q₁ with Q₁ and Q₂; the original r maps compare
R₁ and R₂ with R₂R₁. The comparison maps are proved weak from the actual
replacement records. Brown's full Hom preservation makes the two paths
through this common pair invertible, and the localization universal property
constructs the comparison on both homotopy-category variables. A fixed,
explicit reference choice gives identity and cocycle coherence for all choices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

universe uV vV uC vC

open CategoryTheory CategoryTheory.Functor MonoidalCategory Opposite

namespace HomotopicalAlgebra.EnrichedReplacementChoiceIso

open CategoryTheory.Enriched.BivariantHomChange
open ChosenEnrichedHomLocalization

variable {C : Type uC} [Category.{vC} C] [ModelCategory C]
  (q₁ q₂ : CofibrantReplacementData (C := C))
  (r₁ r₂ : FibrantReplacementData (C := C))

/-- The original second Q is applied to the first Q. -/
def commonQ : C ⥤ C := q₁.Q ⋙ q₂.Q

/-- The original q₂ gives the first source comparison. -/
def qToFirst : commonQ q₁ q₂ ⟶ q₁.Q :=
  whiskerLeft q₁.Q q₂.q ≫ (Functor.rightUnitor q₁.Q).hom

/-- The original Q₂ image of q₁ gives the second source comparison. -/
def qToSecond : commonQ q₁ q₂ ⟶ q₂.Q :=
  whiskerRight q₁.q q₂.Q ≫ (Functor.leftUnitor q₂.Q).hom

/-- The first component is precisely the original q₂ at Q₁X. -/
theorem qToFirst_app (X : C) : (qToFirst q₁ q₂).app X = q₂.q.app (q₁.Q.obj X) := by
  change q₂.q.app (q₁.Q.obj X) ≫ 𝟙 (q₁.Q.obj X) = q₂.q.app (q₁.Q.obj X)
  exact Category.comp_id _

/-- The second component is precisely the original Q₂ image of q₁. -/
theorem qToSecond_app (X : C) : (qToSecond q₁ q₂).app X = q₂.Q.map (q₁.q.app X) := by
  change q₂.Q.map (q₁.q.app X) ≫ 𝟙 (q₂.Q.obj X) = q₂.Q.map (q₁.q.app X)
  exact Category.comp_id _

/-- The common strong Q record has the original composite trivial-fibration counit. -/
def commonQC : CofibrantReplacementData (C := C) where
  Q := commonQ q₁ q₂
  q := qToFirst q₁ q₂ ≫ q₁.q
  q_cofibrant X := q₂.q_cofibrant (q₁.Q.obj X)
  q_trivialFibration X := by
    change trivialFibrations C ((qToFirst q₁ q₂).app X ≫ q₁.q.app X)
    rw [qToFirst_app]
    exact (trivialFibrations C).comp_mem _ _
      (q₂.q_trivialFibration (q₁.Q.obj X)) (q₁.q_trivialFibration X)

/-- The two source comparisons retain the actual q₂ naturality square with q₁. -/
theorem q_square (X : C) :
    (qToFirst q₁ q₂).app X ≫ q₁.q.app X =
      (qToSecond q₁ q₂).app X ≫ q₂.q.app X := by
  rw [qToFirst_app, qToSecond_app]
  have hId : (𝟭 C).map (q₁.q.app X) = q₁.q.app X := rfl
  have h := q₂.q.naturality (q₁.q.app X)
  rw [hId] at h
  exact h.symm

/-- The original second R is applied to the first R. -/
def commonR : C ⥤ C := r₁.R ⋙ r₂.R

/-- The original r₂ gives the first target comparison. -/
def rFromFirst : r₁.R ⟶ commonR r₁ r₂ :=
  (Functor.rightUnitor r₁.R).inv ≫ whiskerLeft r₁.R r₂.r

/-- The original R₂ image of r₁ gives the second target comparison. -/
def rFromSecond : r₂.R ⟶ commonR r₁ r₂ :=
  (Functor.leftUnitor r₂.R).inv ≫ whiskerRight r₁.r r₂.R

/-- The first component is precisely the original r₂ at R₁Y. -/
theorem rFromFirst_app (Y : C) : (rFromFirst r₁ r₂).app Y = r₂.r.app (r₁.R.obj Y) := by
  change 𝟙 (r₁.R.obj Y) ≫ r₂.r.app (r₁.R.obj Y) = r₂.r.app (r₁.R.obj Y)
  exact Category.id_comp _

/-- The second component is precisely the original R₂ image of r₁. -/
theorem rFromSecond_app (Y : C) : (rFromSecond r₁ r₂).app Y = r₂.R.map (r₁.r.app Y) := by
  change 𝟙 (r₂.R.obj Y) ≫ r₂.R.map (r₁.r.app Y) = r₂.R.map (r₁.r.app Y)
  exact Category.id_comp _

/-- The common strong R record has the original composite trivial-cofibration unit. -/
def commonRC : FibrantReplacementData (C := C) where
  R := commonR r₁ r₂
  r := r₁.r ≫ rFromFirst r₁ r₂
  r_fibrant Y := r₂.r_fibrant (r₁.R.obj Y)
  r_trivialCofibration Y := by
    change trivialCofibrations C (r₁.r.app Y ≫ (rFromFirst r₁ r₂).app Y)
    rw [rFromFirst_app]
    exact (trivialCofibrations C).comp_mem _ _
      (r₁.r_trivialCofibration Y) (r₂.r_trivialCofibration (r₁.R.obj Y))

/-- The two target comparisons retain the actual r₂ naturality square with r₁. -/
theorem r_square (Y : C) :
    r₁.r.app Y ≫ (rFromFirst r₁ r₂).app Y =
      r₂.r.app Y ≫ (rFromSecond r₁ r₂).app Y := by
  rw [rFromFirst_app, rFromSecond_app]
  have hId : (𝟭 C).map (r₁.r.app Y) = r₁.r.app Y := rfl
  have h := r₂.r.naturality (r₁.r.app Y)
  rw [hId] at h
  exact h

variable {V : Type uV} [Category.{vV} V] [MonoidalCategory V] [ModelCategory V]
  [EnrichedOrdinaryCategory V C]

/-- The first full Hom path to the common Q/R pair is invertible by the original weak maps. -/
def firstPath (h : HomClassCompatibility (V := V) (C := C)) :
    raw (V := V) q₁ r₁ ≅ raw (commonQC q₁ q₂) (commonRC r₁ r₂) :=
  ProjectedEnrichedHomChange.iso (qToFirst q₁ q₂) (rFromFirst r₁ r₂) h
    q₁.q_cofibrant (commonQC q₁ q₂).q_cofibrant
    r₁.r_fibrant (commonRC r₁ r₂).r_fibrant
    (fun X => by rw [qToFirst_app]; exact (q₂.q_trivialFibration (q₁.Q.obj X)).2)
    (fun Y => by rw [rFromFirst_app]; exact (r₂.r_trivialCofibration (r₁.R.obj Y)).2)

/-- The second full Hom path is invertible by actual Q₂/R₂ weak preservation. -/
def secondPath (h : HomClassCompatibility (V := V) (C := C)) :
    raw (V := V) q₂ r₂ ≅ raw (commonQC q₁ q₂) (commonRC r₁ r₂) :=
  ProjectedEnrichedHomChange.iso (qToSecond q₁ q₂) (rFromSecond r₁ r₂) h
    q₂.q_cofibrant (commonQC q₁ q₂).q_cofibrant
    r₂.r_fibrant (commonRC r₁ r₂).r_fibrant
    (fun X => by
      rw [qToSecond_app]
      exact q₂.q_map_weak (q₁.q.app X) (q₁.q_trivialFibration X).2)
    (fun Y => by
      rw [rFromSecond_app]
      exact r₂.r_map_weak (r₁.r.app Y) (r₁.r_trivialCofibration Y).2)

/-- The first path retains q₂ at Q₁X and r₂ at R₁Y on the entire Hom object. -/
theorem firstPath_app (h : HomClassCompatibility (V := V) (C := C)) (X Y : C) :
    ((firstPath q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (weakEquivalences V).Q.map
        (eHomWhiskerRight V (q₂.q.app (q₁.Q.obj X)) (r₁.R.obj Y) ≫
          eHomWhiskerLeft V ((commonQ q₁ q₂).obj X) (r₂.r.app (r₁.R.obj Y))) := by
  change ((change (qToFirst q₁ q₂) (rFromFirst r₁ r₂)
    (weakEquivalences V).Q).app (op X)).app Y = _
  rw [change_app]
  simp only [component, qToFirst_app, rFromFirst_app]
  rfl

/-- The second path retains the original Q₂(q₁) and R₂(r₁) maps on the entire Hom object. -/
theorem secondPath_app (h : HomClassCompatibility (V := V) (C := C)) (X Y : C) :
    ((secondPath q₁ q₂ r₁ r₂ h).hom.app (op X)).app Y =
      (weakEquivalences V).Q.map
        (eHomWhiskerRight V (q₂.Q.map (q₁.q.app X)) (r₂.R.obj Y) ≫
          eHomWhiskerLeft V ((commonQ q₁ q₂).obj X) (r₂.R.map (r₁.r.app Y))) := by
  change ((change (qToSecond q₁ q₂) (rFromSecond r₁ r₂)
    (weakEquivalences V).Q).app (op X)).app Y = _
  rw [change_app]
  simp only [component, qToSecond_app, rFromSecond_app]
  rfl

/-- The full Hom replacement-choice comparison is constructed through the common original maps. -/
def rawChoiceIso (h : HomClassCompatibility (V := V) (C := C)) :
    raw (V := V) q₁ r₁ ≅ raw q₂ r₂ :=
  firstPath q₁ q₂ r₁ r₂ h ≪≫ (secondPath q₁ q₂ r₁ r₂ h).symm

/-- The replacement-choice comparison lifts naturally in both homotopy-category variables. -/
def derivedChoiceIso (h : HomClassCompatibility (V := V) (C := C)) :
    derived q₁ r₁ h ≅ derived q₂ r₂ h :=
  Localization.lift₂NatIso (weakEquivalences C).Q.op (weakEquivalences C).Q
    (weakEquivalences C).op (weakEquivalences C)
    (raw (V := V) q₁ r₁) (raw q₂ r₂)
    (derived q₁ r₁ h) (derived q₂ r₂ h) (rawChoiceIso q₁ q₂ r₁ r₂ h)

/-- A stated reference choice yields a coherent comparison for every pair of original choices. -/
def coherentIso (q₀ : CofibrantReplacementData (C := C))
    (r₀ : FibrantReplacementData (C := C))
    (h : HomClassCompatibility (V := V) (C := C)) :
    derived q₁ r₁ h ≅ derived q₂ r₂ h :=
  derivedChoiceIso q₁ q₀ r₁ r₀ h ≪≫ (derivedChoiceIso q₂ q₀ r₂ r₀ h).symm

/-- The coherent full-Hom comparison with the same choice is the identity. -/
theorem coherentIso_identity (q₀ : CofibrantReplacementData (C := C))
    (r₀ : FibrantReplacementData (C := C))
    (h : HomClassCompatibility (V := V) (C := C)) :
    coherentIso q₁ q₁ r₁ r₁ q₀ r₀ h = Iso.refl (derived q₁ r₁ h) := by
  simp only [coherentIso, Iso.self_symm_id]

/-- The coherent full-Hom comparisons satisfy the full three-choice cocycle equation. -/
theorem coherentIso_composition
    (q₀ q₃ : CofibrantReplacementData (C := C))
    (r₀ r₃ : FibrantReplacementData (C := C))
    (h : HomClassCompatibility (V := V) (C := C)) :
    coherentIso q₁ q₂ r₁ r₂ q₀ r₀ h ≪≫ coherentIso q₂ q₃ r₂ r₃ q₀ r₀ h =
      coherentIso q₁ q₃ r₁ r₃ q₀ r₀ h := by
  simp only [coherentIso, Iso.trans_assoc, Iso.symm_self_id_assoc]

end HomotopicalAlgebra.EnrichedReplacementChoiceIso
