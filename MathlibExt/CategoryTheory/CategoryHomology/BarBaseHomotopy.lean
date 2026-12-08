/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.CategoryTheory.CategoryHomology.BarBaseFunctoriality
public import MathlibExt.CategoryTheory.NerveHomotopy

/-!
# Coefficient-aware natural-transformation prisms

The universal interval prism on the original source chains is postcomposed
with the actual cylinder functor of a natural transformation. Its coefficient
maps use the original first-object equality transports and coproduct inclusions.
The resulting homotopy compares the original base map of `F` with the coefficient
map induced by `N alpha` followed by the original base map of `G`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe uC vC uD vD uV vV

namespace CategoryTheory.CategoryHomology

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

/-- The actual source-category endpoint inclusion into its interval product. -/
def coefficientBarIntervalInclusion (C : Type uC) [Category.{vC} C] (k : Fin 2) :
    C ⥤ C × Fin 2 :=
  (𝟭 C).prod' ((Functor.const C).obj k)

/-- The universal natural transformation between the two interval endpoints. -/
def coefficientBarIntervalNatTrans (C : Type uC) [Category.{vC} C] :
    coefficientBarIntervalInclusion C 0 ⟶ coefficientBarIntervalInclusion C 1 :=
  NatTrans.prod' (𝟙 (𝟭 C))
    ((Functor.const C).map (homOfLE (show (0 : Fin 2) ≤ 1 from by decide)))

/-- The standard seven-law index homotopy of the original interval inclusions. -/
def coefficientBarUniversalIntervalHomotopy (C : Type uC) [Category.{vC} C] :
    SimplicialObject.Homotopy
      (nerveMap (coefficientBarIntervalInclusion C 0))
      (nerveMap (coefficientBarIntervalInclusion C 1)) :=
  (NatTrans.nerveHomotopy (coefficientBarIntervalNatTrans C)).toSimplicialObjectHomotopy

/-- The universal interval cylinder is the identity on the actual product category. -/
theorem coefficientBarIntervalCylinder_eq_id :
    NatTrans.nerveCylinderFunctor (coefficientBarIntervalNatTrans C) = 𝟭 (C × Fin 2) := by
  apply Functor.hext
  · rintro ⟨x, k⟩
    fin_cases k <;> rfl
  · rintro ⟨x, k⟩ ⟨y, l⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · change HEq ((𝟙 (x, (0 : Fin 2))) ≫ (f ×ₘ 𝟙 (0 : Fin 2))) (f ×ₘ g)
      apply heq_of_eq
      apply Prod.ext
      · exact Category.id_comp f
      · exact Subsingleton.elim _ _
    · change HEq
        ((𝟙 x ×ₘ homOfLE (show (0 : Fin 2) ≤ 1 from by decide)) ≫
          (f ×ₘ 𝟙 (1 : Fin 2))) (f ×ₘ g)
      apply heq_of_eq
      apply Prod.ext
      · exact Category.id_comp f
      · exact Subsingleton.elim _ _
    · exact False.elim ((by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom g))
    · change HEq ((𝟙 (x, (1 : Fin 2))) ≫ (f ×ₘ 𝟙 (1 : Fin 2))) (f ×ₘ g)
      apply heq_of_eq
      apply Prod.ext
      · exact Category.id_comp f
      · exact Subsingleton.elim _ _

/-- The standard interval cut associated to one of the original prism indices. -/
def coefficientBarPrismCut {n : ℕ} (i : Fin (n + 1)) : Fin (n + 2) →o Fin 2 :=
  SSet.stdSimplex.asOrderHom
    (SSet.stdSimplex.objMk₁.{0} (n := n + 1) i.succ.castSucc)

theorem coefficientBarPrismCut_apply {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    coefficientBarPrismCut i k = if k ≤ i.castSucc then 0 else 1 := by
  change (if k.castSucc < i.succ.castSucc then 0 else 1) = _
  have h : k.castSucc < i.succ.castSucc ↔ k ≤ i.castSucc := by
    change k.val < i.val + 1 ↔ k.val ≤ i.val
    omega
  simp only [h]

theorem coefficientBarPrismCut_zero {n : ℕ} (i : Fin (n + 1)) :
    coefficientBarPrismCut i 0 = 0 := by
  rw [coefficientBarPrismCut_apply, ite_eq_left (Fin.zero_le _)]

theorem coefficientBarPrismCut_zero_one {n : ℕ} :
    coefficientBarPrismCut (0 : Fin (n + 1)) (1 : Fin (n + 2)) = 1 := by
  have h : ¬ (1 : Fin (n + 2)) ≤ (0 : Fin (n + 1)).castSucc := by
    rw [Fin.castSucc_zero]
    exact not_le_of_gt Fin.zero_lt_one
  rw [coefficientBarPrismCut_apply, ite_eq_right h]

theorem coefficientBarPrismCut_ne_zero_one {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0) :
    coefficientBarPrismCut i (1 : Fin (n + 3)) = 0 := by
  have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have h : (1 : Fin (n + 3)) ≤ i.castSucc := by
    change 1 ≤ i.val
    exact Nat.one_le_iff_ne_zero.mpr hv
  rw [coefficientBarPrismCut_apply, ite_eq_left h]

/-- The inherited index homotopy is the literal repeated-chain and interval-cut prism. -/
theorem coefficientBarUniversalIntervalHomotopy_h {n : ℕ} (i : Fin (n + 1))
    (c : ComposableArrows C n) :
    (coefficientBarUniversalIntervalHomotopy C).h i c =
      ((nerve C).σ i c).prod' (coefficientBarPrismCut i).toFunctor := by
  change ((NatTrans.nerveCylinderFunctor
    (coefficientBarIntervalNatTrans C)).mapComposableArrows (n + 1)).obj
      (((nerve C).σ i c).prod' (coefficientBarPrismCut i).toFunctor) = _
  rw [coefficientBarIntervalCylinder_eq_id]
  rfl

variable {F G : C ⥤ D}

/-- The actual cylinder functor of `alpha`, with independent source and target levels. -/
def coefficientBarPrismCylinderFunctor (alpha : F ⟶ G) : C × Fin 2 ⥤ D :=
  Prod.swap C (Fin 2) ⋙ Functor.uncurry.obj (ComposableArrows.mk₁ alpha)

theorem coefficientBarPrismCylinderFunctor_obj_zero (alpha : F ⟶ G) (x : C) :
    (coefficientBarPrismCylinderFunctor alpha).obj (x, 0) = F.obj x := rfl

theorem coefficientBarPrismCylinderFunctor_obj_one (alpha : F ⟶ G) (x : C) :
    (coefficientBarPrismCylinderFunctor alpha).obj (x, 1) = G.obj x := rfl

theorem coefficientBarPrismCylinderFunctor_map_zero (alpha : F ⟶ G)
    {x y : C} (f : x ⟶ y) :
    (coefficientBarPrismCylinderFunctor alpha).map (f ×ₘ 𝟙 (0 : Fin 2)) = F.map f := by
  change 𝟙 (F.obj x) ≫ F.map f = F.map f
  exact Category.id_comp _

theorem coefficientBarPrismCylinderFunctor_map_one (alpha : F ⟶ G)
    {x y : C} (f : x ⟶ y) :
    (coefficientBarPrismCylinderFunctor alpha).map (f ×ₘ 𝟙 (1 : Fin 2)) = G.map f := by
  change 𝟙 (G.obj x) ≫ G.map f = G.map f
  exact Category.id_comp _

theorem coefficientBarPrismCylinderFunctor_map_cross (alpha : F ⟶ G) (x : C) :
    (coefficientBarPrismCylinderFunctor alpha).map
      (𝟙 x ×ₘ homOfLE (show (0 : Fin 2) ≤ 1 from by decide)) = alpha.app x := by
  change alpha.app x ≫ G.map (𝟙 x) = alpha.app x
  rw [G.map_id, Category.comp_id]

theorem coefficientBarIntervalInclusion_comp_cylinder_zero (alpha : F ⟶ G) :
    coefficientBarIntervalInclusion C 0 ⋙ coefficientBarPrismCylinderFunctor alpha = F := by
  apply Functor.hext
  · intro x
    rfl
  · intro x y f
    exact heq_of_eq (coefficientBarPrismCylinderFunctor_map_zero alpha f)

theorem coefficientBarIntervalInclusion_comp_cylinder_one (alpha : F ⟶ G) :
    coefficientBarIntervalInclusion C 1 ⋙ coefficientBarPrismCylinderFunctor alpha = G := by
  apply Functor.hext
  · intro x
    rfl
  · intro x y f
    exact heq_of_eq (coefficientBarPrismCylinderFunctor_map_one alpha f)

/-- Postcompose the original universal prism chain through the actual `alpha` cylinder. -/
def coefficientBarPrismChain (alpha : F ⟶ G) {n : ℕ} (i : Fin (n + 1))
    (c : ComposableArrows C n) : ComposableArrows D (n + 1) :=
  ((coefficientBarPrismCylinderFunctor alpha).mapComposableArrows (n + 1)).obj
    ((coefficientBarUniversalIntervalHomotopy C).h i c)

theorem coefficientBarPrismChain_eq (alpha : F ⟶ G) {n : ℕ} (i : Fin (n + 1))
    (c : ComposableArrows C n) :
    coefficientBarPrismChain alpha i c =
      (((nerve C).σ i c).prod' (coefficientBarPrismCut i).toFunctor) ⋙
        coefficientBarPrismCylinderFunctor alpha := by
  rw [coefficientBarPrismChain, coefficientBarUniversalIntervalHomotopy_h]
  rfl

/-- The first object of every original prism is the original `F`-source object. -/
theorem coefficientBarPrismChain_left (alpha : F ⟶ G) {n : ℕ} (i : Fin (n + 1))
    (c : ComposableArrows C n) :
    F.obj c.left = (coefficientBarPrismChain alpha i c).left := by
  rw [coefficientBarPrismChain_eq]
  change F.obj (c.obj 0) =
    (coefficientBarPrismCylinderFunctor alpha).obj
      (((nerve C).σ i c).obj 0, coefficientBarPrismCut i 0)
  rw [coefficientBarPrismCut_zero, nerve.σ_obj, Fin.predAbove_right_zero]
  rfl

private theorem prism_postcomp_face (K : C × Fin 2 ⥤ D) {n : ℕ}
    (i : Fin (n + 2)) (c : ComposableArrows (C × Fin 2) (n + 1)) :
    (nerve D).δ i ((K.mapComposableArrows (n + 1)).obj c) =
      (K.mapComposableArrows n).obj ((nerve (C × Fin 2)).δ i c) := by
  let d : Fin (n + 1) ⥤ Fin (n + 2) :=
    (SimplexCategory.toCat.map (SimplexCategory.δ i)).toFunctor
  change d ⋙ (c ⋙ K) = (d ⋙ c) ⋙ K
  exact (Functor.assoc d c K).symm

private theorem prism_postcomp_degeneracy (K : C × Fin 2 ⥤ D) {n : ℕ}
    (i : Fin (n + 1)) (c : ComposableArrows (C × Fin 2) n) :
    (nerve D).σ i ((K.mapComposableArrows n).obj c) =
      (K.mapComposableArrows (n + 1)).obj ((nerve (C × Fin 2)).σ i c) := by
  let d : Fin (n + 2) ⥤ Fin (n + 1) :=
    (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  change d ⋙ (c ⋙ K) = (d ⋙ c) ⋙ K
  exact (Functor.assoc d c K).symm

theorem coefficientBarPrismChain_zero_face (alpha : F ⟶ G) (n : ℕ)
    (c : ComposableArrows C n) :
    (nerve D).δ (0 : Fin (n + 2)) (coefficientBarPrismChain alpha 0 c) =
      (G.mapComposableArrows n).obj c := by
  unfold coefficientBarPrismChain
  let K := coefficientBarPrismCylinderFunctor alpha
  have h : (nerve (C × Fin 2)).δ (0 : Fin (n + 2))
      ((coefficientBarUniversalIntervalHomotopy C).h (0 : Fin (n + 1)) c) =
        ((coefficientBarIntervalInclusion C 1).mapComposableArrows n).obj c :=
    types_congr_hom
      (X := ComposableArrows C n) (Y := ComposableArrows (C × Fin 2) n)
      ((coefficientBarUniversalIntervalHomotopy C).h_zero_comp_δ_zero n) c
  have hPost := congrArg
    (fun d : ComposableArrows (C × Fin 2) n => (K.mapComposableArrows n).obj d) h
  have hEnd : (K.mapComposableArrows n).obj
      (((coefficientBarIntervalInclusion C 1).mapComposableArrows n).obj c) =
        (G.mapComposableArrows n).obj c := by
    change (c ⋙ coefficientBarIntervalInclusion C 1) ⋙ K = c ⋙ G
    exact (Functor.assoc c (coefficientBarIntervalInclusion C 1) K).trans
      (congrArg (fun L : C ⥤ D => c ⋙ L)
        (coefficientBarIntervalInclusion_comp_cylinder_one alpha))
  exact (prism_postcomp_face K 0
    ((coefficientBarUniversalIntervalHomotopy C).h 0 c)).trans (hPost.trans hEnd)

theorem coefficientBarPrismChain_last_face (alpha : F ⟶ G) (n : ℕ)
    (c : ComposableArrows C n) :
    (nerve D).δ (Fin.last (n + 1)) (coefficientBarPrismChain alpha (Fin.last n) c) =
      (F.mapComposableArrows n).obj c := by
  unfold coefficientBarPrismChain
  let K := coefficientBarPrismCylinderFunctor alpha
  have h : (nerve (C × Fin 2)).δ (Fin.last (n + 1))
      ((coefficientBarUniversalIntervalHomotopy C).h (Fin.last n) c) =
        ((coefficientBarIntervalInclusion C 0).mapComposableArrows n).obj c :=
    types_congr_hom
      (X := ComposableArrows C n) (Y := ComposableArrows (C × Fin 2) n)
      ((coefficientBarUniversalIntervalHomotopy C).h_last_comp_δ_last n) c
  have hPost := congrArg
    (fun d : ComposableArrows (C × Fin 2) n => (K.mapComposableArrows n).obj d) h
  have hEnd : (K.mapComposableArrows n).obj
      (((coefficientBarIntervalInclusion C 0).mapComposableArrows n).obj c) =
        (F.mapComposableArrows n).obj c := by
    change (c ⋙ coefficientBarIntervalInclusion C 0) ⋙ K = c ⋙ F
    exact (Functor.assoc c (coefficientBarIntervalInclusion C 0) K).trans
      (congrArg (fun L : C ⥤ D => c ⋙ L)
        (coefficientBarIntervalInclusion_comp_cylinder_zero alpha))
  exact (prism_postcomp_face K (Fin.last (n + 1))
    ((coefficientBarUniversalIntervalHomotopy C).h (Fin.last n) c)).trans
      (hPost.trans hEnd)

theorem coefficientBarPrismChain_face_of_le (alpha : F ⟶ G) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc)
    (c : ComposableArrows C (n + 1)) :
    (nerve D).δ i.castSucc (coefficientBarPrismChain alpha j.succ c) =
      coefficientBarPrismChain alpha j ((nerve C).δ i c) := by
  unfold coefficientBarPrismChain
  let K := coefficientBarPrismCylinderFunctor alpha
  have h : (nerve (C × Fin 2)).δ i.castSucc
      ((coefficientBarUniversalIntervalHomotopy C).h j.succ c) =
        (coefficientBarUniversalIntervalHomotopy C).h j ((nerve C).δ i c) :=
    types_congr_hom
      (X := ComposableArrows C (n + 1))
      (Y := ComposableArrows (C × Fin 2) (n + 1))
      ((coefficientBarUniversalIntervalHomotopy C).h_succ_comp_δ_castSucc_of_lt i j hij) c
  exact (prism_postcomp_face K i.castSucc
    ((coefficientBarUniversalIntervalHomotopy C).h j.succ c)).trans
      (congrArg (fun d : ComposableArrows (C × Fin 2) (n + 1) =>
        (K.mapComposableArrows (n + 1)).obj d) h)

theorem coefficientBarPrismChain_face_join (alpha : F ⟶ G) {n : ℕ}
    (j : Fin (n + 1)) (c : ComposableArrows C (n + 1)) :
    (nerve D).δ j.castSucc.succ (coefficientBarPrismChain alpha j.succ c) =
      (nerve D).δ j.castSucc.succ (coefficientBarPrismChain alpha j.castSucc c) := by
  unfold coefficientBarPrismChain
  let K := coefficientBarPrismCylinderFunctor alpha
  have h : (nerve (C × Fin 2)).δ j.castSucc.succ
      ((coefficientBarUniversalIntervalHomotopy C).h j.succ c) =
        (nerve (C × Fin 2)).δ j.castSucc.succ
          ((coefficientBarUniversalIntervalHomotopy C).h j.castSucc c) :=
    types_congr_hom
      (X := ComposableArrows C (n + 1))
      (Y := ComposableArrows (C × Fin 2) (n + 1))
      ((coefficientBarUniversalIntervalHomotopy C).h_succ_comp_δ_castSucc_succ j) c
  have hPost := congrArg (fun d : ComposableArrows (C × Fin 2) (n + 1) =>
    (K.mapComposableArrows (n + 1)).obj d) h
  exact (prism_postcomp_face K j.castSucc.succ
    ((coefficientBarUniversalIntervalHomotopy C).h j.succ c)).trans
      (hPost.trans (prism_postcomp_face K j.castSucc.succ
        ((coefficientBarUniversalIntervalHomotopy C).h j.castSucc c)).symm)

theorem coefficientBarPrismChain_face_of_lt (alpha : F ⟶ G) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i)
    (c : ComposableArrows C (n + 1)) :
    (nerve D).δ i.succ (coefficientBarPrismChain alpha j.castSucc c) =
      coefficientBarPrismChain alpha j ((nerve C).δ i c) := by
  unfold coefficientBarPrismChain
  let K := coefficientBarPrismCylinderFunctor alpha
  have h : (nerve (C × Fin 2)).δ i.succ
      ((coefficientBarUniversalIntervalHomotopy C).h j.castSucc c) =
        (coefficientBarUniversalIntervalHomotopy C).h j ((nerve C).δ i c) :=
    types_congr_hom
      (X := ComposableArrows C (n + 1))
      (Y := ComposableArrows (C × Fin 2) (n + 1))
      ((coefficientBarUniversalIntervalHomotopy C).h_castSucc_comp_δ_succ_of_lt i j hji) c
  exact (prism_postcomp_face K i.succ
    ((coefficientBarUniversalIntervalHomotopy C).h j.castSucc c)).trans
      (congrArg (fun d : ComposableArrows (C × Fin 2) (n + 1) =>
        (K.mapComposableArrows (n + 1)).obj d) h)

theorem coefficientBarPrismChain_degeneracy_of_le (alpha : F ⟶ G) {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≤ j) (c : ComposableArrows C n) :
    (nerve D).σ i.castSucc (coefficientBarPrismChain alpha j c) =
      coefficientBarPrismChain alpha j.succ ((nerve C).σ i c) := by
  unfold coefficientBarPrismChain
  let K := coefficientBarPrismCylinderFunctor alpha
  have h : (nerve (C × Fin 2)).σ i.castSucc
      ((coefficientBarUniversalIntervalHomotopy C).h j c) =
        (coefficientBarUniversalIntervalHomotopy C).h j.succ ((nerve C).σ i c) :=
    types_congr_hom
      (X := ComposableArrows C n)
      (Y := ComposableArrows (C × Fin 2) (n + 2))
      ((coefficientBarUniversalIntervalHomotopy C).h_comp_σ_castSucc_of_le i j hij) c
  exact (prism_postcomp_degeneracy K i.castSucc
    ((coefficientBarUniversalIntervalHomotopy C).h j c)).trans
      (congrArg (fun d : ComposableArrows (C × Fin 2) (n + 2) =>
        (K.mapComposableArrows (n + 2)).obj d) h)

theorem coefficientBarPrismChain_degeneracy_of_ge (alpha : F ⟶ G) {n : ℕ}
    (i j : Fin (n + 1)) (hji : j ≤ i) (c : ComposableArrows C n) :
    (nerve D).σ i.succ (coefficientBarPrismChain alpha j c) =
      coefficientBarPrismChain alpha j.castSucc ((nerve C).σ i c) := by
  unfold coefficientBarPrismChain
  let K := coefficientBarPrismCylinderFunctor alpha
  have h : (nerve (C × Fin 2)).σ i.succ
      ((coefficientBarUniversalIntervalHomotopy C).h j c) =
        (coefficientBarUniversalIntervalHomotopy C).h j.castSucc ((nerve C).σ i c) :=
    types_congr_hom
      (X := ComposableArrows C n)
      (Y := ComposableArrows (C × Fin 2) (n + 2))
      ((coefficientBarUniversalIntervalHomotopy C).h_comp_σ_succ_of_lt i j hji) c
  exact (prism_postcomp_degeneracy K i.succ
    ((coefficientBarUniversalIntervalHomotopy C).h j c)).trans
      (congrArg (fun d : ComposableArrows (C × Fin 2) (n + 2) =>
        (K.mapComposableArrows (n + 2)).obj d) h)

/-- The first crossing ends at the original `G`-source object. -/
theorem coefficientBarPrismChain_zero_obj_one (alpha : F ⟶ G) {n : ℕ}
    (c : ComposableArrows C n) :
    G.obj c.left = (coefficientBarPrismChain alpha 0 c).obj' 1 := by
  rw [coefficientBarPrismChain_eq]
  change G.obj (c.obj 0) = (coefficientBarPrismCylinderFunctor alpha).obj
    (((nerve C).σ (0 : Fin (n + 1)) c).obj (1 : Fin (n + 2)),
      coefficientBarPrismCut (0 : Fin (n + 1)) (1 : Fin (n + 2)))
  rw [coefficientBarPrismCut_zero_one, nerve.σ_obj]
  have h : (0 : Fin (n + 1)).predAbove (1 : Fin (n + 2)) = 0 := by
    rw [← Fin.succ_zero_eq_one' (n := n + 1), Fin.predAbove_zero_succ]
  rw [h]
  rfl

/-- A later prism retains the first `F`-arrow and its target object. -/
theorem coefficientBarPrismChain_ne_zero_obj_one (alpha : F ⟶ G) {n : ℕ}
    (i : Fin (n + 2)) (hi : i ≠ 0) (c : ComposableArrows C (n + 1)) :
    F.obj (c.obj' 1) = (coefficientBarPrismChain alpha i c).obj' 1 := by
  rw [coefficientBarPrismChain_eq]
  change F.obj (c.obj (1 : Fin (n + 2))) =
    (coefficientBarPrismCylinderFunctor alpha).obj
      (((nerve C).σ i c).obj (1 : Fin (n + 3)),
        coefficientBarPrismCut i (1 : Fin (n + 3)))
  rw [coefficientBarPrismCut_ne_zero_one i hi, nerve.σ_obj]
  have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have hle : (1 : Fin (n + 2)) ≤ i := by
    change 1 ≤ i.val
    exact Nat.one_le_iff_ne_zero.mpr hv
  have hcast : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := by
    apply Fin.ext
    simp
  have h : i.predAbove (1 : Fin (n + 3)) = (1 : Fin (n + 2)) := by
    rw [← hcast]
    exact Fin.predAbove_castSucc_of_le i _ hle
  rw [h]
  rfl

private theorem interval_hom_heq {a b a' b' : Fin 2}
    (ha : a = a') (hb : b = b') (f : a ⟶ b) (g : a' ⟶ b') : HEq f g := by
  cases ha
  cases hb
  exact heq_of_eq (Subsingleton.elim _ _)

universe uE vE

private theorem finiteFunctor_map_heq {E : Type uE} [Category.{vE} E] {n : ℕ}
    (H : Fin (n + 1) ⥤ E) {a b a' b' : Fin (n + 1)}
    (ha : a = a') (hb : b = b') (f : a ⟶ b) (g : a' ⟶ b') :
    HEq (H.map f) (H.map g) := by
  cases ha
  cases hb
  exact heq_of_eq (congrArg H.map (Subsingleton.elim _ _))

private theorem prism_product_hom_heq {a b a' b' : C} {k l k' l' : Fin 2}
    (ha : a = a') (hb : b = b') (hk : k = k') (hl : l = l')
    (f : a ⟶ b) (f' : a' ⟶ b') (g : k ⟶ l) (g' : k' ⟶ l')
    (hf : HEq f f') (hg : HEq g g') : HEq (f ×ₘ g) (f' ×ₘ g') := by
  cases ha
  cases hb
  cases hk
  cases hl
  exact heq_of_eq (Prod.ext (eq_of_heq hf) (eq_of_heq hg))

private theorem cylinder_map_heq (alpha : F ⟶ G)
    {a b a' b' : C × Fin 2} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) (g : a' ⟶ b') (hfg : HEq f g) :
    HEq ((coefficientBarPrismCylinderFunctor alpha).map f)
      ((coefficientBarPrismCylinderFunctor alpha).map g) := by
  cases ha
  cases hb
  rw [eq_of_heq hfg]

private theorem prism_zero_first_arrow_heq (alpha : F ⟶ G) {n : ℕ}
    (c : ComposableArrows C n) :
    HEq ((coefficientBarPrismChain alpha 0 c).map' 0 1) (alpha.app c.left) := by
  let d : Fin (n + 2) ⥤ Fin (n + 1) :=
    (SimplexCategory.toCat.map (SimplexCategory.σ (0 : Fin (n + 1)))).toFunctor
  let s : ComposableArrows C (n + 1) := d ⋙ c
  let t := (coefficientBarPrismCut (0 : Fin (n + 1))).toFunctor
  let f : (0 : Fin (n + 2)) ⟶ 1 := homOfLE (Fin.zero_le _)
  let g : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  have hd0 : d.obj 0 = 0 := Fin.predAbove_right_zero (i := (0 : Fin (n + 1)))
  have hd1 : d.obj (1 : Fin (n + 2)) = 0 := by
    change (0 : Fin (n + 1)).predAbove (1 : Fin (n + 2)) = 0
    rw [← Fin.succ_zero_eq_one' (n := n + 1), Fin.predAbove_zero_succ]
  have hs0 : s.obj 0 = c.left := congrArg c.obj hd0
  have hs1 : s.obj (1 : Fin (n + 2)) = c.left := congrArg c.obj hd1
  have ht0 : t.obj 0 = 0 := coefficientBarPrismCut_zero _
  have ht1 : t.obj (1 : Fin (n + 2)) = 1 := coefficientBarPrismCut_zero_one
  have hc : HEq (s.map f) (𝟙 c.left) := by
    change HEq (c.map (d.map f)) (𝟙 (c.obj (0 : Fin (n + 1))))
    have h := finiteFunctor_map_heq c hd0 hd1 (d.map f) (𝟙 (0 : Fin (n + 1)))
    simpa only [_root_.CategoryTheory.Functor.map_id] using h
  have hg : HEq (t.map f) g := interval_hom_heq ht0 ht1 _ _
  have hp := prism_product_hom_heq hs0 hs1 ht0 ht1
    (s.map f) (𝟙 c.left) (t.map f) g hc hg
  have hm := cylinder_map_heq alpha (Prod.ext hs0 ht0) (Prod.ext hs1 ht1)
    (s.map f ×ₘ t.map f) (𝟙 c.left ×ₘ g) hp
  rw [coefficientBarPrismChain_eq]
  change HEq ((coefficientBarPrismCylinderFunctor alpha).map
    (s.map f ×ₘ t.map f)) (alpha.app c.left)
  exact hm.trans (heq_of_eq (coefficientBarPrismCylinderFunctor_map_cross alpha c.left))

private theorem prism_ne_zero_first_arrow_heq (alpha : F ⟶ G) {n : ℕ}
    (i : Fin (n + 2)) (hi : i ≠ 0) (c : ComposableArrows C (n + 1)) :
    HEq ((coefficientBarPrismChain alpha i c).map' 0 1) (F.map (c.map' 0 1)) := by
  let d : Fin (n + 3) ⥤ Fin (n + 2) :=
    (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  let s : ComposableArrows C (n + 2) := d ⋙ c
  let t := (coefficientBarPrismCut i).toFunctor
  let f : (0 : Fin (n + 3)) ⟶ 1 := homOfLE (Fin.zero_le _)
  let g : (0 : Fin (n + 2)) ⟶ 1 := homOfLE (Fin.zero_le _)
  have hd0 : d.obj 0 = 0 := Fin.predAbove_right_zero (i := i)
  have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
  have hle : (1 : Fin (n + 2)) ≤ i := by
    change 1 ≤ i.val
    exact Nat.one_le_iff_ne_zero.mpr hv
  have hcast : (1 : Fin (n + 2)).castSucc = (1 : Fin (n + 3)) := by
    apply Fin.ext
    simp
  have hd1 : d.obj (1 : Fin (n + 3)) = (1 : Fin (n + 2)) := by
    change i.predAbove (1 : Fin (n + 3)) = (1 : Fin (n + 2))
    rw [← hcast]
    exact Fin.predAbove_castSucc_of_le i _ hle
  have hs0 : s.obj 0 = c.left := congrArg c.obj hd0
  have hs1 : s.obj (1 : Fin (n + 3)) = c.obj' 1 := congrArg c.obj hd1
  have ht0 : t.obj 0 = 0 := coefficientBarPrismCut_zero _
  have ht1 : t.obj (1 : Fin (n + 3)) = 0 := coefficientBarPrismCut_ne_zero_one i hi
  have hc : HEq (s.map f) (c.map g) := finiteFunctor_map_heq c hd0 hd1 (d.map f) g
  have hg : HEq (t.map f) (𝟙 (0 : Fin 2)) := interval_hom_heq ht0 ht1 _ _
  have hp := prism_product_hom_heq hs0 hs1 ht0 ht1
    (s.map f) (c.map g) (t.map f) (𝟙 (0 : Fin 2)) hc hg
  have hm := cylinder_map_heq alpha (Prod.ext hs0 ht0) (Prod.ext hs1 ht1)
    (s.map f ×ₘ t.map f) (c.map g ×ₘ 𝟙 (0 : Fin 2)) hp
  rw [coefficientBarPrismChain_eq]
  change HEq ((coefficientBarPrismCylinderFunctor alpha).map
    (s.map f ×ₘ t.map f)) (F.map (c.map g))
  exact hm.trans (heq_of_eq (coefficientBarPrismCylinderFunctor_map_zero alpha (c.map g)))

private theorem transport_square_of_heq {a b a' b' : D}
    (f : a ⟶ b) (g : a' ⟶ b') (ha : a = a') (hb : b = b') (hfg : HEq f g) :
    eqToHom ha ≫ g = f ≫ eqToHom hb := by
  have h := (conj_eqToHom_iff_heq f g ha hb).2 hfg
  rw [h]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The actual first crossing, with both original source-object transports. -/
theorem coefficientBarPrismChain_zero_first_arrow (alpha : F ⟶ G) {n : ℕ}
    (c : ComposableArrows C n) :
    eqToHom (coefficientBarPrismChain_left alpha 0 c) ≫
        (coefficientBarPrismChain alpha 0 c).map' 0 1 =
      alpha.app c.left ≫ eqToHom (coefficientBarPrismChain_zero_obj_one alpha c) := by
  exact transport_square_of_heq _ _ _ _ (prism_zero_first_arrow_heq alpha c).symm

/-- Later prisms retain the original first `F`-arrow with its actual equality transports. -/
theorem coefficientBarPrismChain_ne_zero_first_arrow (alpha : F ⟶ G) {n : ℕ}
    (i : Fin (n + 2)) (hi : i ≠ 0) (c : ComposableArrows C (n + 1)) :
    eqToHom (coefficientBarPrismChain_left alpha i c) ≫
        (coefficientBarPrismChain alpha i c).map' 0 1 =
      F.map (c.map' 0 1) ≫
        eqToHom (coefficientBarPrismChain_ne_zero_obj_one alpha i hi c) := by
  exact transport_square_of_heq _ _ _ _ (prism_ne_zero_first_arrow_heq alpha i hi c).symm

/-- In degree zero the original prism is the actual component edge of `alpha`. -/
theorem coefficientBarPrismChain_degree_zero (alpha : F ⟶ G) (x : C) :
    coefficientBarPrismChain alpha 0 (ComposableArrows.mk₀ x) =
      ComposableArrows.mk₁ (alpha.app x) := by
  have hleft : (coefficientBarPrismChain alpha 0 (ComposableArrows.mk₀ x)).left =
      (ComposableArrows.mk₁ (alpha.app x)).left :=
    (coefficientBarPrismChain_left alpha 0 (ComposableArrows.mk₀ x)).symm
  have hright : (coefficientBarPrismChain alpha 0 (ComposableArrows.mk₀ x)).right =
      (ComposableArrows.mk₁ (alpha.app x)).right :=
    (coefficientBarPrismChain_zero_obj_one alpha (ComposableArrows.mk₀ x)).symm
  apply ComposableArrows.ext₁ hleft hright
  exact (conj_eqToHom_iff_heq
    (coefficientBarPrismChain alpha 0 (ComposableArrows.mk₀ x)).hom
    (ComposableArrows.mk₁ (alpha.app x)).hom hleft hright).2
    (prism_zero_first_arrow_heq alpha (ComposableArrows.mk₀ x))

variable {V : Type uV} [Category.{vV} V]

section Coefficients

variable [HasCoproducts.{max uC vC} V] [HasCoproducts.{max uD vD} V]

/-- The actual coefficient prism map, descended from the original chain summands. -/
def coefficientBarBasePrismMap (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ}
    (i : Fin (n + 1)) : coefficientBarObj (F ⋙ N) n ⟶ coefficientBarObj N (n + 1) :=
  Sigma.desc (f := coefficientBarFamily (F ⋙ N) n)
    (fun c : ComposableArrows C n =>
      eqToHom (congrArg N.obj (coefficientBarPrismChain_left alpha i c)) ≫
        coefficientBarι N (coefficientBarPrismChain alpha i c))

/-- Every prism summand retains the original coefficient at `F(c.left)`. -/
@[reassoc]
theorem coefficientBarι_basePrismMap (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ}
    (i : Fin (n + 1)) (c : ComposableArrows C n) :
    coefficientBarι (F ⋙ N) c ≫ coefficientBarBasePrismMap alpha N i =
      eqToHom (congrArg N.obj (coefficientBarPrismChain_left alpha i c)) ≫
        coefficientBarι N (coefficientBarPrismChain alpha i c) :=
  Sigma.ι_comp_desc _ c

omit [HasCoproducts.{max uC vC} V] in
private theorem coefficientBarι_congr_transport (N : D ⥤ V) {n : ℕ} {a : D}
    {c d : ComposableArrows D n} (hc : a = c.left) (hd : a = d.left) (h : c = d) :
    eqToHom (congrArg N.obj hc) ≫ coefficientBarι N c =
      eqToHom (congrArg N.obj hd) ≫ coefficientBarι N d := by
  cases h
  rfl

omit [HasCoproducts.{max uC vC} V] in
private theorem coefficientBarι_transport_comp (N : D ⥤ V) {n : ℕ}
    {a b : D} (d : ComposableArrows D n) (h₁ : a = b) (h₂ : b = d.left) :
    eqToHom (congrArg N.obj h₁) ≫
        (eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N d) =
      eqToHom (congrArg N.obj (h₁.trans h₂)) ≫ coefficientBarι N d := by
  cases h₁
  cases h₂
  simp only [eqToHom_refl, Category.id_comp]

omit [HasCoproducts.{max uC vC} V] [HasCoproducts.{max uD vD} V] in
private theorem coefficientBarι_face_transport {E : Type uE} [Category.{vE} E]
    [HasCoproducts.{max uE vE} V] (P : E ⥤ V) {n : ℕ}
    (i : Fin (n + 2)) (hi : i ≠ 0) (c : ComposableArrows E (n + 1)) :
    coefficientBarι P c ≫ coefficientBarFace P i =
      eqToHom (congrArg P.obj
        (face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) c)) ≫
          coefficientBarι P ((nerve E).δ i c) := by
  let d : ComposableArrows E n :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ i)).toFunctor
  have hHead : c.left = d.left :=
    face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) c
  have hFace : coefficientBarι P c ≫ coefficientBarFace P i =
      coefficientFaceHom P i c ≫ coefficientBarι P d :=
    coefficientBarι_face P i c
  have hArrow : faceLeftHom i c = eqToHom hHead := by
    have hidx : i.succAbove (0 : Fin (n + 1)) = 0 :=
      Fin.succAbove_ne_zero_zero hi
    have hh : (homOfLE (Fin.zero_le (i.succAbove 0)) :
        (0 : Fin (n + 2)) ⟶ i.succAbove 0) = eqToHom hidx.symm :=
      Subsingleton.elim _ _
    change c.map (homOfLE (Fin.zero_le (i.succAbove 0))) = eqToHom hHead
    exact (congrArg
      (fun f : (0 : Fin (n + 2)) ⟶ i.succAbove 0 => c.map f) hh).trans
        (eqToHom_map c hidx.symm)
  have hCoeff : coefficientFaceHom P i c = eqToHom (congrArg P.obj hHead) :=
    (congrArg (fun f : c.left ⟶ d.left => P.map f) hArrow).trans
      (eqToHom_map P hHead)
  change coefficientBarι P c ≫ coefficientBarFace P i =
    eqToHom (congrArg P.obj hHead) ≫ coefficientBarι P d
  exact hFace.trans (congrArg
    (fun f : P.obj c.left ⟶ P.obj d.left => f ≫ coefficientBarι P d) hCoeff)

omit [HasCoproducts.{max uC vC} V] [HasCoproducts.{max uD vD} V] in
private theorem degeneracyLeftHom_eq_transport {E : Type uE} [Category.{vE} E]
    {n : ℕ} (i : Fin (n + 1)) (c : ComposableArrows E n) :
    degeneracyLeftHom i c = eqToHom (degeneracy_left_eq (i := i) c) := by
  have h : i.predAbove (0 : Fin (n + 2)) = 0 := Fin.predAbove_right_zero (i := i)
  have hh : (homOfLE (Fin.zero_le (i.predAbove 0)) :
      (0 : Fin (n + 1)) ⟶ i.predAbove 0) = eqToHom h.symm :=
    Subsingleton.elim _ _
  change c.map (homOfLE (Fin.zero_le (i.predAbove 0))) =
    eqToHom (congrArg c.obj h.symm)
  exact (congrArg
    (fun f : (0 : Fin (n + 1)) ⟶ i.predAbove 0 => c.map f) hh).trans
      (eqToHom_map c h.symm)

omit [HasCoproducts.{max uC vC} V] [HasCoproducts.{max uD vD} V] in
private theorem coefficientBarι_degeneracy_transport {E : Type uE} [Category.{vE} E]
    [HasCoproducts.{max uE vE} V] (P : E ⥤ V) {n : ℕ}
    (i : Fin (n + 1)) (c : ComposableArrows E n) :
    coefficientBarι P c ≫ coefficientBarDegeneracy P i =
      eqToHom (congrArg P.obj (degeneracy_left_eq (i := i) c)) ≫
        coefficientBarι P ((nerve E).σ i c) := by
  let d : ComposableArrows E (n + 1) :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  have hHead : c.left = d.left := degeneracy_left_eq (i := i) c
  have hDeg : coefficientBarι P c ≫ coefficientBarDegeneracy P i =
      coefficientDegeneracyHom P i c ≫ coefficientBarι P d :=
    coefficientBarι_degeneracy P i c
  have hArrow : degeneracyLeftHom i c = eqToHom hHead :=
    degeneracyLeftHom_eq_transport i c
  have hCoeff : coefficientDegeneracyHom P i c = eqToHom (congrArg P.obj hHead) :=
    (congrArg (fun f : c.left ⟶ d.left => P.map f) hArrow).trans
      (eqToHom_map P hHead)
  change coefficientBarι P c ≫ coefficientBarDegeneracy P i =
    eqToHom (congrArg P.obj hHead) ≫ coefficientBarι P d
  exact hDeg.trans (congrArg
    (fun f : P.obj c.left ⟶ P.obj d.left => f ≫ coefficientBarι P d) hCoeff)

private theorem coefficientBarι_prism_face_transport (alpha : F ⟶ G) (N : D ⥤ V)
    {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2)) (hi : i ≠ 0)
    (c : ComposableArrows C n) :
    coefficientBarι (F ⋙ N) c ≫
        (coefficientBarBasePrismMap alpha N j ≫ coefficientBarFace N i) =
      eqToHom (congrArg N.obj
        ((coefficientBarPrismChain_left alpha j c).trans
          (face_left_eq_of_ne_zero (fun h => hi (Fin.ext h))
            (coefficientBarPrismChain alpha j c)))) ≫
        coefficientBarι N ((nerve D).δ i (coefficientBarPrismChain alpha j c)) := by
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j c
  let d : ComposableArrows D n :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ i)).toFunctor
  have h₁ : F.obj c.left = p.left := coefficientBarPrismChain_left alpha j c
  have h₂ : p.left = d.left := face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) p
  have hPrism : coefficientBarι (F ⋙ N) c ≫ coefficientBarBasePrismMap alpha N j =
      eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N p :=
    coefficientBarι_basePrismMap alpha N j c
  have hFace : coefficientBarι N p ≫ coefficientBarFace N i =
      eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N d :=
    coefficientBarι_face_transport N i hi p
  change coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j ≫ coefficientBarFace N i) =
    eqToHom (congrArg N.obj (h₁.trans h₂)) ≫ coefficientBarι N d
  calc
    _ = (coefficientBarι (F ⋙ N) c ≫ coefficientBarBasePrismMap alpha N j) ≫
        coefficientBarFace N i := (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N p) ≫
        coefficientBarFace N i :=
      congrArg (fun f : N.obj (F.obj c.left) ⟶ coefficientBarObj N (n + 1) =>
        f ≫ coefficientBarFace N i) hPrism
    _ = eqToHom (congrArg N.obj h₁) ≫
        (coefficientBarι N p ≫ coefficientBarFace N i) := Category.assoc _ _ _
    _ = eqToHom (congrArg N.obj h₁) ≫
        (eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N d) :=
      congrArg (fun f : N.obj p.left ⟶ coefficientBarObj N n =>
        eqToHom (congrArg N.obj h₁) ≫ f) hFace
    _ = _ := coefficientBarι_transport_comp N d h₁ h₂

private theorem coefficientBarι_face_prism_transport (alpha : F ⟶ G) (N : D ⥤ V)
    {n : ℕ} (i : Fin (n + 2)) (hi : i ≠ 0) (j : Fin (n + 1))
    (c : ComposableArrows C (n + 1)) :
    coefficientBarι (F ⋙ N) c ≫
        (coefficientBarFace (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j) =
      eqToHom (congrArg N.obj
        ((congrArg F.obj (face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) c)).trans
          (coefficientBarPrismChain_left alpha j ((nerve C).δ i c)))) ≫
        coefficientBarι N (coefficientBarPrismChain alpha j ((nerve C).δ i c)) := by
  let d : ComposableArrows C n :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ i)).toFunctor
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j d
  have hHead : c.left = d.left := face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) c
  have h₁ : F.obj c.left = F.obj d.left := congrArg F.obj hHead
  have h₂ : F.obj d.left = p.left := coefficientBarPrismChain_left alpha j d
  have hFace : coefficientBarι (F ⋙ N) c ≫ coefficientBarFace (F ⋙ N) i =
      eqToHom (congrArg N.obj h₁) ≫ coefficientBarι (F ⋙ N) d :=
    coefficientBarι_face_transport (F ⋙ N) i hi c
  have hPrism : coefficientBarι (F ⋙ N) d ≫ coefficientBarBasePrismMap alpha N j =
      eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N p :=
    coefficientBarι_basePrismMap alpha N j d
  change coefficientBarι (F ⋙ N) c ≫
      (coefficientBarFace (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j) =
    eqToHom (congrArg N.obj (h₁.trans h₂)) ≫ coefficientBarι N p
  calc
    _ = (coefficientBarι (F ⋙ N) c ≫ coefficientBarFace (F ⋙ N) i) ≫
        coefficientBarBasePrismMap alpha N j := (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg N.obj h₁) ≫ coefficientBarι (F ⋙ N) d) ≫
        coefficientBarBasePrismMap alpha N j :=
      congrArg (fun f : N.obj (F.obj c.left) ⟶ coefficientBarObj (F ⋙ N) n =>
        f ≫ coefficientBarBasePrismMap alpha N j) hFace
    _ = eqToHom (congrArg N.obj h₁) ≫
        (coefficientBarι (F ⋙ N) d ≫ coefficientBarBasePrismMap alpha N j) :=
      Category.assoc _ _ _
    _ = eqToHom (congrArg N.obj h₁) ≫
        (eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N p) :=
      congrArg (fun f : N.obj (F.obj d.left) ⟶ coefficientBarObj N (n + 1) =>
        eqToHom (congrArg N.obj h₁) ≫ f) hPrism
    _ = _ := coefficientBarι_transport_comp N p h₁ h₂

private theorem coefficientBarι_prism_face_zero (alpha : F ⟶ G) (N : D ⥤ V)
    {n : ℕ} (j : Fin (n + 1)) (c : ComposableArrows C n) :
    coefficientBarι (F ⋙ N) c ≫
        (coefficientBarBasePrismMap alpha N j ≫ coefficientBarFace N (0 : Fin (n + 2))) =
      eqToHom (congrArg N.obj (coefficientBarPrismChain_left alpha j c)) ≫
        N.map ((coefficientBarPrismChain alpha j c).map' 0 1) ≫
          coefficientBarι N ((nerve D).δ 0 (coefficientBarPrismChain alpha j c)) := by
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j c
  let d : ComposableArrows D n :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ (0 : Fin (n + 2)))).toFunctor
  have hHead : F.obj c.left = p.left := coefficientBarPrismChain_left alpha j c
  have hPrism : coefficientBarι (F ⋙ N) c ≫ coefficientBarBasePrismMap alpha N j =
      eqToHom (congrArg N.obj hHead) ≫ coefficientBarι N p :=
    coefficientBarι_basePrismMap alpha N j c
  have hFace : coefficientBarι N p ≫ coefficientBarFace N (0 : Fin (n + 2)) =
      N.map (p.map' 0 1) ≫ coefficientBarι N d :=
    coefficientBarι_face_zero N p
  change coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j ≫ coefficientBarFace N (0 : Fin (n + 2))) =
    eqToHom (congrArg N.obj hHead) ≫ (N.map (p.map' 0 1) ≫ coefficientBarι N d)
  calc
    _ = (coefficientBarι (F ⋙ N) c ≫ coefficientBarBasePrismMap alpha N j) ≫
        coefficientBarFace N (0 : Fin (n + 2)) := (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg N.obj hHead) ≫ coefficientBarι N p) ≫
        coefficientBarFace N (0 : Fin (n + 2)) :=
      congrArg (fun f : N.obj (F.obj c.left) ⟶ coefficientBarObj N (n + 1) =>
        f ≫ coefficientBarFace N (0 : Fin (n + 2))) hPrism
    _ = eqToHom (congrArg N.obj hHead) ≫
        (coefficientBarι N p ≫ coefficientBarFace N (0 : Fin (n + 2))) :=
      Category.assoc _ _ _
    _ = _ := congrArg (fun f : N.obj p.left ⟶ coefficientBarObj N n =>
      eqToHom (congrArg N.obj hHead) ≫ f) hFace

private theorem coefficientBarι_face_zero_prism (alpha : F ⟶ G) (N : D ⥤ V)
    {n : ℕ} (j : Fin (n + 1)) (c : ComposableArrows C (n + 1)) :
    coefficientBarι (F ⋙ N) c ≫
        (coefficientBarFace (F ⋙ N) (0 : Fin (n + 2)) ≫
          coefficientBarBasePrismMap alpha N j) =
      N.map (F.map (c.map' 0 1)) ≫
        eqToHom (congrArg N.obj
          (coefficientBarPrismChain_left alpha j ((nerve C).δ 0 c))) ≫
          coefficientBarι N (coefficientBarPrismChain alpha j ((nerve C).δ 0 c)) := by
  let d : ComposableArrows C n :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ (0 : Fin (n + 2)))).toFunctor
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j d
  have hHead : F.obj d.left = p.left := coefficientBarPrismChain_left alpha j d
  have hFace : coefficientBarι (F ⋙ N) c ≫ coefficientBarFace (F ⋙ N) (0 : Fin (n + 2)) =
      N.map (F.map (c.map' 0 1)) ≫ coefficientBarι (F ⋙ N) d :=
    coefficientBarι_face_zero (F ⋙ N) c
  have hPrism : coefficientBarι (F ⋙ N) d ≫ coefficientBarBasePrismMap alpha N j =
      eqToHom (congrArg N.obj hHead) ≫ coefficientBarι N p :=
    coefficientBarι_basePrismMap alpha N j d
  change coefficientBarι (F ⋙ N) c ≫
      (coefficientBarFace (F ⋙ N) (0 : Fin (n + 2)) ≫ coefficientBarBasePrismMap alpha N j) =
    N.map (F.map (c.map' 0 1)) ≫ (eqToHom (congrArg N.obj hHead) ≫ coefficientBarι N p)
  calc
    _ = (coefficientBarι (F ⋙ N) c ≫ coefficientBarFace (F ⋙ N) (0 : Fin (n + 2))) ≫
        coefficientBarBasePrismMap alpha N j := (Category.assoc _ _ _).symm
    _ = (N.map (F.map (c.map' 0 1)) ≫ coefficientBarι (F ⋙ N) d) ≫
        coefficientBarBasePrismMap alpha N j :=
      congrArg (fun f : N.obj (F.obj c.left) ⟶ coefficientBarObj (F ⋙ N) n =>
        f ≫ coefficientBarBasePrismMap alpha N j) hFace
    _ = N.map (F.map (c.map' 0 1)) ≫
        (coefficientBarι (F ⋙ N) d ≫ coefficientBarBasePrismMap alpha N j) :=
      Category.assoc _ _ _
    _ = _ := congrArg (fun f : N.obj (F.obj d.left) ⟶ coefficientBarObj N (n + 1) =>
      N.map (F.map (c.map' 0 1)) ≫ f) hPrism

private theorem coefficientBarι_prism_degeneracy_transport
    (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 2))
    (c : ComposableArrows C n) :
    coefficientBarι (F ⋙ N) c ≫
        (coefficientBarBasePrismMap alpha N j ≫ coefficientBarDegeneracy N i) =
      eqToHom (congrArg N.obj
        ((coefficientBarPrismChain_left alpha j c).trans
          (degeneracy_left_eq (i := i) (coefficientBarPrismChain alpha j c)))) ≫
        coefficientBarι N ((nerve D).σ i (coefficientBarPrismChain alpha j c)) := by
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j c
  let d : ComposableArrows D (n + 2) :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  have h₁ : F.obj c.left = p.left := coefficientBarPrismChain_left alpha j c
  have h₂ : p.left = d.left := degeneracy_left_eq (i := i) p
  have hPrism : coefficientBarι (F ⋙ N) c ≫ coefficientBarBasePrismMap alpha N j =
      eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N p :=
    coefficientBarι_basePrismMap alpha N j c
  have hDeg : coefficientBarι N p ≫ coefficientBarDegeneracy N i =
      eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N d :=
    coefficientBarι_degeneracy_transport N i p
  change coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j ≫ coefficientBarDegeneracy N i) =
    eqToHom (congrArg N.obj (h₁.trans h₂)) ≫ coefficientBarι N d
  calc
    _ = (coefficientBarι (F ⋙ N) c ≫ coefficientBarBasePrismMap alpha N j) ≫
        coefficientBarDegeneracy N i := (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N p) ≫
        coefficientBarDegeneracy N i :=
      congrArg (fun f : N.obj (F.obj c.left) ⟶ coefficientBarObj N (n + 1) =>
        f ≫ coefficientBarDegeneracy N i) hPrism
    _ = eqToHom (congrArg N.obj h₁) ≫
        (coefficientBarι N p ≫ coefficientBarDegeneracy N i) := Category.assoc _ _ _
    _ = eqToHom (congrArg N.obj h₁) ≫
        (eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N d) :=
      congrArg (fun f : N.obj p.left ⟶ coefficientBarObj N (n + 2) =>
        eqToHom (congrArg N.obj h₁) ≫ f) hDeg
    _ = _ := coefficientBarι_transport_comp N d h₁ h₂

private theorem coefficientBarι_degeneracy_prism_transport
    (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2))
    (c : ComposableArrows C n) :
    coefficientBarι (F ⋙ N) c ≫
        (coefficientBarDegeneracy (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j) =
      eqToHom (congrArg N.obj
        ((congrArg F.obj (degeneracy_left_eq (i := i) c)).trans
          (coefficientBarPrismChain_left alpha j ((nerve C).σ i c)))) ≫
        coefficientBarι N (coefficientBarPrismChain alpha j ((nerve C).σ i c)) := by
  let d : ComposableArrows C (n + 1) :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  let p : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j d
  have hHead : c.left = d.left := degeneracy_left_eq (i := i) c
  have h₁ : F.obj c.left = F.obj d.left := congrArg F.obj hHead
  have h₂ : F.obj d.left = p.left := coefficientBarPrismChain_left alpha j d
  have hDeg : coefficientBarι (F ⋙ N) c ≫ coefficientBarDegeneracy (F ⋙ N) i =
      eqToHom (congrArg N.obj h₁) ≫ coefficientBarι (F ⋙ N) d :=
    coefficientBarι_degeneracy_transport (F ⋙ N) i c
  have hPrism : coefficientBarι (F ⋙ N) d ≫ coefficientBarBasePrismMap alpha N j =
      eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N p :=
    coefficientBarι_basePrismMap alpha N j d
  change coefficientBarι (F ⋙ N) c ≫
      (coefficientBarDegeneracy (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j) =
    eqToHom (congrArg N.obj (h₁.trans h₂)) ≫ coefficientBarι N p
  calc
    _ = (coefficientBarι (F ⋙ N) c ≫ coefficientBarDegeneracy (F ⋙ N) i) ≫
        coefficientBarBasePrismMap alpha N j := (Category.assoc _ _ _).symm
    _ = (eqToHom (congrArg N.obj h₁) ≫ coefficientBarι (F ⋙ N) d) ≫
        coefficientBarBasePrismMap alpha N j :=
      congrArg (fun f : N.obj (F.obj c.left) ⟶ coefficientBarObj (F ⋙ N) (n + 1) =>
        f ≫ coefficientBarBasePrismMap alpha N j) hDeg
    _ = eqToHom (congrArg N.obj h₁) ≫
        (coefficientBarι (F ⋙ N) d ≫ coefficientBarBasePrismMap alpha N j) :=
      Category.assoc _ _ _
    _ = eqToHom (congrArg N.obj h₁) ≫
        (eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N p) :=
      congrArg (fun f : N.obj (F.obj d.left) ⟶ coefficientBarObj N (n + 2) =>
        eqToHom (congrArg N.obj h₁) ≫ f) hPrism
    _ = _ := coefficientBarι_transport_comp N p h₁ h₂

private theorem coefficientBarPrism_zero_face (alpha : F ⟶ G) (N : D ⥤ V) (n : ℕ) :
    coefficientBarBasePrismMap alpha N (0 : Fin (n + 1)) ≫
        coefficientBarFace N (0 : Fin (n + 2)) =
      coefficientBarMap (Functor.whiskerRight alpha N) n ≫ coefficientBarBaseMap G N n := by
  apply coefficientBar_hom_ext (F ⋙ N)
  intro c
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha 0 c
  let d : ComposableArrows D n :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ (0 : Fin (n + 2)))).toFunctor
  let g : ComposableArrows D n := (G.mapComposableArrows n).obj c
  have h₀ : F.obj c.left = p.left := coefficientBarPrismChain_left alpha 0 c
  have h₁ : G.obj c.left = d.left := coefficientBarPrismChain_zero_obj_one alpha c
  have hFirst : eqToHom h₀ ≫ p.map' 0 1 = alpha.app c.left ≫ eqToHom h₁ :=
    coefficientBarPrismChain_zero_first_arrow alpha c
  have hN : eqToHom (congrArg N.obj h₀) ≫ N.map (p.map' 0 1) =
      N.map (alpha.app c.left) ≫ eqToHom (congrArg N.obj h₁) := by
    have h := congrArg (fun f : F.obj c.left ⟶ d.left => N.map f) hFirst
    have hMapped : N.map (eqToHom h₀) ≫ N.map (p.map' 0 1) =
        N.map (alpha.app c.left) ≫ N.map (eqToHom h₁) :=
      (N.map_comp (eqToHom h₀) (p.map' 0 1)).symm.trans
        (h.trans (N.map_comp (alpha.app c.left) (eqToHom h₁)))
    simpa only [eqToHom_map] using hMapped
  have hSource : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N (0 : Fin (n + 1)) ≫
        coefficientBarFace N (0 : Fin (n + 2))) =
      eqToHom (congrArg N.obj h₀) ≫ (N.map (p.map' 0 1) ≫ coefficientBarι N d) :=
    coefficientBarι_prism_face_zero alpha N 0 c
  have hIndex : d = g := coefficientBarPrismChain_zero_face alpha n c
  have hTransport : eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N d =
      coefficientBarι N g :=
    (coefficientBarι_congr_transport N h₁ rfl hIndex).trans (Category.id_comp _)
  have hMap : coefficientBarι (F ⋙ N) c ≫
      coefficientBarMap (Functor.whiskerRight alpha N) n =
      N.map (alpha.app c.left) ≫ coefficientBarι (G ⋙ N) c :=
    coefficientBarι_map (Functor.whiskerRight alpha N) c
  have hBase : coefficientBarι (G ⋙ N) c ≫ coefficientBarBaseMap G N n =
      coefficientBarι N g := coefficientBarι_baseMap G N c
  have hTarget : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarMap (Functor.whiskerRight alpha N) n ≫ coefficientBarBaseMap G N n) =
      N.map (alpha.app c.left) ≫ coefficientBarι N g := by
    calc
      _ = (coefficientBarι (F ⋙ N) c ≫
          coefficientBarMap (Functor.whiskerRight alpha N) n) ≫
          coefficientBarBaseMap G N n := (Category.assoc _ _ _).symm
      _ = (N.map (alpha.app c.left) ≫ coefficientBarι (G ⋙ N) c) ≫
          coefficientBarBaseMap G N n :=
        congrArg (fun f : N.obj (F.obj c.left) ⟶ coefficientBarObj (G ⋙ N) n =>
          f ≫ coefficientBarBaseMap G N n) hMap
      _ = N.map (alpha.app c.left) ≫
          (coefficientBarι (G ⋙ N) c ≫ coefficientBarBaseMap G N n) :=
        Category.assoc _ _ _
      _ = _ := congrArg (fun f : N.obj (G.obj c.left) ⟶ coefficientBarObj N n =>
        N.map (alpha.app c.left) ≫ f) hBase
  calc
    _ = eqToHom (congrArg N.obj h₀) ≫
        (N.map (p.map' 0 1) ≫ coefficientBarι N d) := hSource
    _ = (eqToHom (congrArg N.obj h₀) ≫ N.map (p.map' 0 1)) ≫
        coefficientBarι N d := (Category.assoc _ _ _).symm
    _ = (N.map (alpha.app c.left) ≫ eqToHom (congrArg N.obj h₁)) ≫
        coefficientBarι N d :=
      congrArg (fun f : N.obj (F.obj c.left) ⟶ N.obj d.left =>
        f ≫ coefficientBarι N d) hN
    _ = N.map (alpha.app c.left) ≫
        (eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N d) := Category.assoc _ _ _
    _ = N.map (alpha.app c.left) ≫ coefficientBarι N g :=
      congrArg (fun f : N.obj (G.obj c.left) ⟶ coefficientBarObj N n =>
        N.map (alpha.app c.left) ≫ f) hTransport
    _ = _ := hTarget.symm

private theorem coefficientBarPrism_last_face (alpha : F ⟶ G) (N : D ⥤ V) (n : ℕ) :
    coefficientBarBasePrismMap alpha N (Fin.last n) ≫
        coefficientBarFace N (Fin.last (n + 1)) = coefficientBarBaseMap F N n := by
  apply coefficientBar_hom_ext (F ⋙ N)
  intro c
  have hi : Fin.last (n + 1) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change n + 1 = 0 at hv
    exact Nat.succ_ne_zero n hv
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha (Fin.last n) c
  let d : ComposableArrows D n :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ (Fin.last (n + 1)))).toFunctor
  let f : ComposableArrows D n := (F.mapComposableArrows n).obj c
  have h₀ : F.obj c.left = p.left := coefficientBarPrismChain_left alpha (Fin.last n) c
  have h₁ : p.left = d.left := face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) p
  have hSource : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N (Fin.last n) ≫
        coefficientBarFace N (Fin.last (n + 1))) =
      eqToHom (congrArg N.obj (h₀.trans h₁)) ≫ coefficientBarι N d :=
    coefficientBarι_prism_face_transport alpha N _ _ hi c
  have hIndex : d = f := coefficientBarPrismChain_last_face alpha n c
  have hTransport : eqToHom (congrArg N.obj (h₀.trans h₁)) ≫ coefficientBarι N d =
      coefficientBarι N f :=
    (coefficientBarι_congr_transport N (h₀.trans h₁) rfl hIndex).trans (Category.id_comp _)
  have hBase : coefficientBarι (F ⋙ N) c ≫ coefficientBarBaseMap F N n =
      coefficientBarι N f := coefficientBarι_baseMap F N c
  exact hSource.trans (hTransport.trans hBase.symm)

private theorem coefficientBarPrism_face_of_le (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hij : i ≤ j.castSucc) :
    coefficientBarBasePrismMap alpha N j.succ ≫ coefficientBarFace N i.castSucc =
      coefficientBarFace (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j := by
  apply coefficientBar_hom_ext (F ⋙ N)
  intro c
  by_cases hi : i = 0
  · subst i
    let p : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j.succ c
    let d : ComposableArrows D (n + 1) :=
      p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ (0 : Fin (n + 3)))).toFunctor
    let c₀ : ComposableArrows C n :=
      c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ (0 : Fin (n + 2)))).toFunctor
    let q : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j c₀
    have h₀ : F.obj c.left = p.left := coefficientBarPrismChain_left alpha j.succ c
    have h₁ : F.obj (c.obj' 1) = d.left :=
      coefficientBarPrismChain_ne_zero_obj_one alpha j.succ (Fin.succ_ne_zero j) c
    have h₂ : F.obj (c.obj' 1) = q.left := coefficientBarPrismChain_left alpha j c₀
    have hFirst : eqToHom h₀ ≫ p.map' 0 1 = F.map (c.map' 0 1) ≫ eqToHom h₁ :=
      coefficientBarPrismChain_ne_zero_first_arrow alpha j.succ (Fin.succ_ne_zero j) c
    have hN : eqToHom (congrArg N.obj h₀) ≫ N.map (p.map' 0 1) =
        N.map (F.map (c.map' 0 1)) ≫ eqToHom (congrArg N.obj h₁) := by
      have h := congrArg (fun f : F.obj c.left ⟶ d.left => N.map f) hFirst
      have hMapped : N.map (eqToHom h₀) ≫ N.map (p.map' 0 1) =
          N.map (F.map (c.map' 0 1)) ≫ N.map (eqToHom h₁) :=
        (N.map_comp (eqToHom h₀) (p.map' 0 1)).symm.trans
          (h.trans (N.map_comp (F.map (c.map' 0 1)) (eqToHom h₁)))
      simpa only [eqToHom_map] using hMapped
    have hSource : coefficientBarι (F ⋙ N) c ≫
        (coefficientBarBasePrismMap alpha N j.succ ≫ coefficientBarFace N (0 : Fin (n + 3))) =
        eqToHom (congrArg N.obj h₀) ≫ (N.map (p.map' 0 1) ≫ coefficientBarι N d) :=
      coefficientBarι_prism_face_zero alpha N j.succ c
    have hIndex : d = q := coefficientBarPrismChain_face_of_le alpha 0 j hij c
    have hTransport : eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N d =
        eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N q :=
      coefficientBarι_congr_transport N h₁ h₂ hIndex
    have hTarget : coefficientBarι (F ⋙ N) c ≫
        (coefficientBarFace (F ⋙ N) (0 : Fin (n + 2)) ≫ coefficientBarBasePrismMap alpha N j) =
        N.map (F.map (c.map' 0 1)) ≫
          (eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N q) :=
      coefficientBarι_face_zero_prism alpha N j c
    calc
      _ = eqToHom (congrArg N.obj h₀) ≫
          (N.map (p.map' 0 1) ≫ coefficientBarι N d) := hSource
      _ = (eqToHom (congrArg N.obj h₀) ≫ N.map (p.map' 0 1)) ≫
          coefficientBarι N d := (Category.assoc _ _ _).symm
      _ = (N.map (F.map (c.map' 0 1)) ≫ eqToHom (congrArg N.obj h₁)) ≫
          coefficientBarι N d :=
        congrArg (fun f : N.obj (F.obj c.left) ⟶ N.obj d.left =>
          f ≫ coefficientBarι N d) hN
      _ = N.map (F.map (c.map' 0 1)) ≫
          (eqToHom (congrArg N.obj h₁) ≫ coefficientBarι N d) := Category.assoc _ _ _
      _ = N.map (F.map (c.map' 0 1)) ≫
          (eqToHom (congrArg N.obj h₂) ≫ coefficientBarι N q) :=
        congrArg (fun f : N.obj (F.obj (c.obj' 1)) ⟶ coefficientBarObj N (n + 1) =>
          N.map (F.map (c.map' 0 1)) ≫ f) hTransport
      _ = _ := hTarget.symm
  · have hi' : i.castSucc ≠ 0 := by
      intro h
      apply hi
      exact Fin.ext (congrArg (fun k : Fin (n + 3) => k.val) h)
    let p : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j.succ c
    let d : ComposableArrows D (n + 1) :=
      p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ i.castSucc)).toFunctor
    let cᵢ : ComposableArrows C n :=
      c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ i)).toFunctor
    let q : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j cᵢ
    have hd : F.obj c.left = d.left :=
      (coefficientBarPrismChain_left alpha j.succ c).trans
        (face_left_eq_of_ne_zero (fun h => hi' (Fin.ext h)) p)
    have hq : F.obj c.left = q.left :=
      (congrArg F.obj (face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) c)).trans
        (coefficientBarPrismChain_left alpha j cᵢ)
    have hSource : coefficientBarι (F ⋙ N) c ≫
        (coefficientBarBasePrismMap alpha N j.succ ≫ coefficientBarFace N i.castSucc) =
        eqToHom (congrArg N.obj hd) ≫ coefficientBarι N d :=
      coefficientBarι_prism_face_transport alpha N _ _ hi' c
    have hTarget : coefficientBarι (F ⋙ N) c ≫
        (coefficientBarFace (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j) =
        eqToHom (congrArg N.obj hq) ≫ coefficientBarι N q :=
      coefficientBarι_face_prism_transport alpha N i hi j c
    have hIndex : d = q := coefficientBarPrismChain_face_of_le alpha i j hij c
    exact hSource.trans ((coefficientBarι_congr_transport N hd hq hIndex).trans hTarget.symm)

private theorem coefficientBarPrism_face_join (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ}
    (j : Fin (n + 1)) :
    coefficientBarBasePrismMap alpha N j.succ ≫ coefficientBarFace N j.castSucc.succ =
      coefficientBarBasePrismMap alpha N j.castSucc ≫ coefficientBarFace N j.castSucc.succ := by
  apply coefficientBar_hom_ext (F ⋙ N)
  intro c
  let p : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j.succ c
  let q : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j.castSucc c
  let dp : ComposableArrows D (n + 1) :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ j.castSucc.succ)).toFunctor
  let dq : ComposableArrows D (n + 1) :=
    q.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ j.castSucc.succ)).toFunctor
  have hp : F.obj c.left = dp.left :=
    (coefficientBarPrismChain_left alpha j.succ c).trans
      (face_left_eq_of_ne_zero (fun h => Fin.succ_ne_zero _ (Fin.ext h)) p)
  have hq : F.obj c.left = dq.left :=
    (coefficientBarPrismChain_left alpha j.castSucc c).trans
      (face_left_eq_of_ne_zero (fun h => Fin.succ_ne_zero _ (Fin.ext h)) q)
  have hSource : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j.succ ≫ coefficientBarFace N j.castSucc.succ) =
      eqToHom (congrArg N.obj hp) ≫ coefficientBarι N dp :=
    coefficientBarι_prism_face_transport alpha N _ _ (Fin.succ_ne_zero _) c
  have hTarget : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j.castSucc ≫ coefficientBarFace N j.castSucc.succ) =
      eqToHom (congrArg N.obj hq) ≫ coefficientBarι N dq :=
    coefficientBarι_prism_face_transport alpha N _ _ (Fin.succ_ne_zero _) c
  have hIndex : dp = dq := coefficientBarPrismChain_face_join alpha j c
  exact hSource.trans ((coefficientBarι_congr_transport N hp hq hIndex).trans hTarget.symm)

private theorem coefficientBarPrism_face_of_lt (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ}
    (i : Fin (n + 2)) (j : Fin (n + 1)) (hji : j.castSucc < i) :
    coefficientBarBasePrismMap alpha N j.castSucc ≫ coefficientBarFace N i.succ =
      coefficientBarFace (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j := by
  apply coefficientBar_hom_ext (F ⋙ N)
  intro c
  have hi : i ≠ 0 := by
    intro h
    subst i
    exact (not_lt_of_ge (Fin.zero_le _)) hji
  let p : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j.castSucc c
  let dp : ComposableArrows D (n + 1) :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ i.succ)).toFunctor
  let cᵢ : ComposableArrows C n :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.δ i)).toFunctor
  let q : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j cᵢ
  have hp : F.obj c.left = dp.left :=
    (coefficientBarPrismChain_left alpha j.castSucc c).trans
      (face_left_eq_of_ne_zero (fun h => Fin.succ_ne_zero _ (Fin.ext h)) p)
  have hq : F.obj c.left = q.left :=
    (congrArg F.obj (face_left_eq_of_ne_zero (fun h => hi (Fin.ext h)) c)).trans
      (coefficientBarPrismChain_left alpha j cᵢ)
  have hSource : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j.castSucc ≫ coefficientBarFace N i.succ) =
      eqToHom (congrArg N.obj hp) ≫ coefficientBarι N dp :=
    coefficientBarι_prism_face_transport alpha N _ _ (Fin.succ_ne_zero _) c
  have hTarget : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarFace (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j) =
      eqToHom (congrArg N.obj hq) ≫ coefficientBarι N q :=
    coefficientBarι_face_prism_transport alpha N i hi j c
  have hIndex : dp = q := coefficientBarPrismChain_face_of_lt alpha i j hji c
  exact hSource.trans ((coefficientBarι_congr_transport N hp hq hIndex).trans hTarget.symm)

private theorem coefficientBarPrism_degeneracy_of_le (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ}
    (i j : Fin (n + 1)) (hij : i ≤ j) :
    coefficientBarBasePrismMap alpha N j ≫ coefficientBarDegeneracy N i.castSucc =
      coefficientBarDegeneracy (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j.succ := by
  apply coefficientBar_hom_ext (F ⋙ N)
  intro c
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j c
  let dp : ComposableArrows D (n + 2) :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.σ i.castSucc)).toFunctor
  let cᵢ : ComposableArrows C (n + 1) :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  let q : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j.succ cᵢ
  have hp : F.obj c.left = dp.left :=
    (coefficientBarPrismChain_left alpha j c).trans (degeneracy_left_eq (i := i.castSucc) p)
  have hq : F.obj c.left = q.left :=
    (congrArg F.obj (degeneracy_left_eq (i := i) c)).trans
      (coefficientBarPrismChain_left alpha j.succ cᵢ)
  have hSource : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j ≫ coefficientBarDegeneracy N i.castSucc) =
      eqToHom (congrArg N.obj hp) ≫ coefficientBarι N dp :=
    coefficientBarι_prism_degeneracy_transport alpha N j i.castSucc c
  have hTarget : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarDegeneracy (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j.succ) =
      eqToHom (congrArg N.obj hq) ≫ coefficientBarι N q :=
    coefficientBarι_degeneracy_prism_transport alpha N i j.succ c
  have hIndex : dp = q := coefficientBarPrismChain_degeneracy_of_le alpha i j hij c
  exact hSource.trans ((coefficientBarι_congr_transport N hp hq hIndex).trans hTarget.symm)

private theorem coefficientBarPrism_degeneracy_of_ge (alpha : F ⟶ G) (N : D ⥤ V) {n : ℕ}
    (i j : Fin (n + 1)) (hji : j ≤ i) :
    coefficientBarBasePrismMap alpha N j ≫ coefficientBarDegeneracy N i.succ =
      coefficientBarDegeneracy (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j.castSucc := by
  apply coefficientBar_hom_ext (F ⋙ N)
  intro c
  let p : ComposableArrows D (n + 1) := coefficientBarPrismChain alpha j c
  let dp : ComposableArrows D (n + 2) :=
    p.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.σ i.succ)).toFunctor
  let cᵢ : ComposableArrows C (n + 1) :=
    c.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.σ i)).toFunctor
  let q : ComposableArrows D (n + 2) := coefficientBarPrismChain alpha j.castSucc cᵢ
  have hp : F.obj c.left = dp.left :=
    (coefficientBarPrismChain_left alpha j c).trans (degeneracy_left_eq (i := i.succ) p)
  have hq : F.obj c.left = q.left :=
    (congrArg F.obj (degeneracy_left_eq (i := i) c)).trans
      (coefficientBarPrismChain_left alpha j.castSucc cᵢ)
  have hSource : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarBasePrismMap alpha N j ≫ coefficientBarDegeneracy N i.succ) =
      eqToHom (congrArg N.obj hp) ≫ coefficientBarι N dp :=
    coefficientBarι_prism_degeneracy_transport alpha N j i.succ c
  have hTarget : coefficientBarι (F ⋙ N) c ≫
      (coefficientBarDegeneracy (F ⋙ N) i ≫ coefficientBarBasePrismMap alpha N j.castSucc) =
      eqToHom (congrArg N.obj hq) ≫ coefficientBarι N q :=
    coefficientBarι_degeneracy_prism_transport alpha N i j.castSucc c
  have hIndex : dp = q := coefficientBarPrismChain_degeneracy_of_ge alpha i j hji c
  exact hSource.trans ((coefficientBarι_congr_transport N hp hq hIndex).trans hTarget.symm)

/-- The original coefficient-aware homotopy induced by a natural transformation of base functors. -/
def coefficientBarBaseSimplicialHomotopyOfNatTrans (alpha : F ⟶ G) (N : D ⥤ V) :
    SimplicialObject.Homotopy (coefficientBarBaseSimplicialMap F N)
      (coefficientBarSimplicialMap (Functor.whiskerRight alpha N) ≫
        coefficientBarBaseSimplicialMap G N) where
  h i := coefficientBarBasePrismMap alpha N i
  h_zero_comp_δ_zero n := by
    have hδ := coefficientBarSimplicial_map_δ N (0 : Fin (n + 2))
    exact (congrArg
      (fun f : coefficientBarObj N (n + 1) ⟶ coefficientBarObj N n =>
        coefficientBarBasePrismMap alpha N (0 : Fin (n + 1)) ≫ f) hδ).trans
          (coefficientBarPrism_zero_face alpha N n)
  h_last_comp_δ_last n := by
    have hδ := coefficientBarSimplicial_map_δ N (Fin.last (n + 1))
    exact (congrArg
      (fun f : coefficientBarObj N (n + 1) ⟶ coefficientBarObj N n =>
        coefficientBarBasePrismMap alpha N (Fin.last n) ≫ f) hδ).trans
          (coefficientBarPrism_last_face alpha N n)
  h_succ_comp_δ_castSucc_of_lt {n} i j hij := by
    have hδN := coefficientBarSimplicial_map_δ N i.castSucc
    have hδF := coefficientBarSimplicial_map_δ (F ⋙ N) i
    have hSource := congrArg
      (fun f : coefficientBarObj N (n + 2) ⟶ coefficientBarObj N (n + 1) =>
        coefficientBarBasePrismMap alpha N j.succ ≫ f) hδN
    have hTarget := congrArg
      (fun f : coefficientBarObj (F ⋙ N) (n + 1) ⟶ coefficientBarObj (F ⋙ N) n =>
        f ≫ coefficientBarBasePrismMap alpha N j) hδF
    exact hSource.trans ((coefficientBarPrism_face_of_le alpha N i j hij).trans hTarget.symm)
  h_succ_comp_δ_castSucc_succ {n} j := by
    have hδ := coefficientBarSimplicial_map_δ N j.castSucc.succ
    have hSource := congrArg
      (fun f : coefficientBarObj N (n + 2) ⟶ coefficientBarObj N (n + 1) =>
        coefficientBarBasePrismMap alpha N j.succ ≫ f) hδ
    have hTarget := congrArg
      (fun f : coefficientBarObj N (n + 2) ⟶ coefficientBarObj N (n + 1) =>
        coefficientBarBasePrismMap alpha N j.castSucc ≫ f) hδ
    exact hSource.trans ((coefficientBarPrism_face_join alpha N j).trans hTarget.symm)
  h_castSucc_comp_δ_succ_of_lt {n} i j hji := by
    have hδN := coefficientBarSimplicial_map_δ N i.succ
    have hδF := coefficientBarSimplicial_map_δ (F ⋙ N) i
    have hSource := congrArg
      (fun f : coefficientBarObj N (n + 2) ⟶ coefficientBarObj N (n + 1) =>
        coefficientBarBasePrismMap alpha N j.castSucc ≫ f) hδN
    have hTarget := congrArg
      (fun f : coefficientBarObj (F ⋙ N) (n + 1) ⟶ coefficientBarObj (F ⋙ N) n =>
        f ≫ coefficientBarBasePrismMap alpha N j) hδF
    exact hSource.trans ((coefficientBarPrism_face_of_lt alpha N i j hji).trans hTarget.symm)
  h_comp_σ_castSucc_of_le {n} i j hij := by
    have hσN := coefficientBarSimplicial_map_σ N i.castSucc
    have hσF := coefficientBarSimplicial_map_σ (F ⋙ N) i
    have hSource := congrArg
      (fun f : coefficientBarObj N (n + 1) ⟶ coefficientBarObj N (n + 2) =>
        coefficientBarBasePrismMap alpha N j ≫ f) hσN
    have hTarget := congrArg
      (fun f : coefficientBarObj (F ⋙ N) n ⟶ coefficientBarObj (F ⋙ N) (n + 1) =>
        f ≫ coefficientBarBasePrismMap alpha N j.succ) hσF
    exact hSource.trans ((coefficientBarPrism_degeneracy_of_le alpha N i j hij).trans hTarget.symm)
  h_comp_σ_succ_of_lt {n} i j hji := by
    have hσN := coefficientBarSimplicial_map_σ N i.succ
    have hσF := coefficientBarSimplicial_map_σ (F ⋙ N) i
    have hSource := congrArg
      (fun f : coefficientBarObj N (n + 1) ⟶ coefficientBarObj N (n + 2) =>
        coefficientBarBasePrismMap alpha N j ≫ f) hσN
    have hTarget := congrArg
      (fun f : coefficientBarObj (F ⋙ N) n ⟶ coefficientBarObj (F ⋙ N) (n + 1) =>
        f ≫ coefficientBarBasePrismMap alpha N j.castSucc) hσF
    exact hSource.trans ((coefficientBarPrism_degeneracy_of_ge alpha N i j hji).trans hTarget.symm)

/-- Every component of the public homotopy is the original coefficient prism map. -/
theorem coefficientBarBaseSimplicialHomotopyOfNatTrans_h (alpha : F ⟶ G) (N : D ⥤ V)
    {n : ℕ} (i : Fin (n + 1)) :
    (coefficientBarBaseSimplicialHomotopyOfNatTrans alpha N).h i =
      coefficientBarBasePrismMap alpha N i := rfl

/-- The public homotopy retains every original chain inclusion and its first coefficient. -/
@[reassoc]
theorem coefficientBarι_baseSimplicialHomotopyOfNatTrans (alpha : F ⟶ G) (N : D ⥤ V)
    {n : ℕ} (i : Fin (n + 1)) (c : ComposableArrows C n) :
    coefficientBarι (F ⋙ N) c ≫
        (coefficientBarBaseSimplicialHomotopyOfNatTrans alpha N).h i =
      eqToHom (congrArg N.obj (coefficientBarPrismChain_left alpha i c)) ≫
        coefficientBarι N (coefficientBarPrismChain alpha i c) :=
  coefficientBarι_basePrismMap alpha N i c

/-- The degree-zero homotopy summand is the actual component edge with coefficient `N(Fx)`. -/
@[reassoc]
theorem coefficientBarBaseSimplicialHomotopyOfNatTrans_degree_zero
    (alpha : F ⟶ G) (N : D ⥤ V) (x : C) :
    coefficientBarι (F ⋙ N) (ComposableArrows.mk₀ x) ≫
        (coefficientBarBaseSimplicialHomotopyOfNatTrans alpha N).h (0 : Fin 1) =
      coefficientBarι N (ComposableArrows.mk₁ (alpha.app x)) := by
  let c : ComposableArrows C 0 := ComposableArrows.mk₀ x
  let p : ComposableArrows D 1 := coefficientBarPrismChain alpha 0 c
  let q : ComposableArrows D 1 := ComposableArrows.mk₁ (alpha.app x)
  have hHead : F.obj c.left = p.left := coefficientBarPrismChain_left alpha 0 c
  have hPrism : coefficientBarι (F ⋙ N) c ≫
      coefficientBarBasePrismMap alpha N (0 : Fin 1) =
      eqToHom (congrArg N.obj hHead) ≫ coefficientBarι N p :=
    coefficientBarι_basePrismMap alpha N 0 c
  have hIndex : p = q := coefficientBarPrismChain_degree_zero alpha x
  have hTransport : eqToHom (congrArg N.obj hHead) ≫ coefficientBarι N p =
      coefficientBarι N q :=
    (coefficientBarι_congr_transport N hHead rfl hIndex).trans (Category.id_comp _)
  exact hPrism.trans hTransport

end Coefficients

end CategoryTheory.CategoryHomology

end
