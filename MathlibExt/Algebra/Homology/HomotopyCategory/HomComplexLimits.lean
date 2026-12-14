/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Algebra.Category.Grp.Limits

/-!
# Limits and graded sections of Hom complexes

For a fixed cochain complex `A`, postcomposition gives a functor from
cochain complexes in a preadditive category to the native Hom complexes
of abelian groups. Evaluation of cochains at a triplet gives the original
degreewise projection equations. These equations construct a limit cone
and identify `HomComplex A (limit T)` with `limit (T ⋙ functorRight A)`.

A family of degreewise right inverses of a cochain map also gives right
inverses on each degree of the Hom complex. The family need not commute
with differentials, and is used only as a graded family.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uJ vJ

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (A : CochainComplex C ℤ)

/-- Postcomposition acts on the original native cochains in every degree. -/
def mapRight {X Y : CochainComplex C ℤ} (f : X ⟶ Y) :
    CochainComplex.HomComplex A X ⟶ CochainComplex.HomComplex A Y where
  f n := AddCommGrpCat.ofHom
    { toFun := fun z => z.comp (Cochain.ofHom f) (add_zero n)
      map_zero' := Cochain.zero_comp _ _
      map_add' := fun z z' => Cochain.add_comp z z' _ _ }
  comm' n m _ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change δ n m (z.comp (Cochain.ofHom f) (add_zero n)) =
      (δ n m z).comp (Cochain.ofHom f) (add_zero m)
    exact δ_comp_ofHom z f m

/-- The component of postcomposition is the original cochain component
followed by the original degreewise map. -/
@[simp]
theorem mapRight_f_v {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (n : ℤ) (z : Cochain A X n) (p q : ℤ) (hpq : p + n = q) :
    ((mapRight A f).f n z).v p q hpq = z.v p q hpq ≫ f.f q := by
  change (z.comp (Cochain.ofHom f) (add_zero n)).v p q hpq =
    z.v p q hpq ≫ f.f q
  simpa only [Cochain.ofHom_v] using
    (Cochain.comp_zero_cochain_v z (Cochain.ofHom f) p q hpq)

/-- The native Hom complexes and their postcomposition maps form a functor. -/
def functorRight : CochainComplex C ℤ ⥤ CochainComplex AddCommGrpCat.{v} ℤ where
  obj X := CochainComplex.HomComplex A X
  map f := mapRight A f
  map_id X := by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change z.comp (Cochain.ofHom (𝟙 X)) (add_zero n) = z
    exact Cochain.comp_id z
  map_comp f g := by
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change z.comp (Cochain.ofHom (f ≫ g)) (add_zero n) =
      (z.comp (Cochain.ofHom f) (add_zero n)).comp (Cochain.ofHom g) (add_zero n)
    rw [Cochain.ofHom_comp]
    exact (Cochain.comp_assoc_of_second_is_zero_cochain z
      (Cochain.ofHom f) (Cochain.ofHom g) (add_zero n)).symm

instance : (functorRight A).Additive where
  map_add := by
    intro X Y f g
    apply HomologicalComplex.hom_ext
    intro n
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro z
    change z.comp (Cochain.ofHom (f + g)) (add_zero n) =
      z.comp (Cochain.ofHom f) (add_zero n) + z.comp (Cochain.ofHom g) (add_zero n)
    simpa only [Cochain.ofHom_add] using
      (Cochain.comp_add (show Cochain A X n from z)
        (Cochain.ofHom f) (Cochain.ofHom g) (add_zero n))

section Limits

variable {J : Type uJ} [Category.{vJ} J] [HasLimitsOfShape J C]
  (T : J ⥤ CochainComplex C ℤ)

private def tripletCone (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x : s.pt) (t : Triplet n) :
    Cone (T ⋙ HomologicalComplex.eval C (.up ℤ) t.q) where
  pt := A.X t.p
  π :=
    { app := fun j => ((s.π.app j).hom x).v t.p t.q t.hpq
      naturality i j f := by
        change (𝟙 (A.X t.p)) ≫ ((s.π.app j).hom x).v t.p t.q t.hpq =
          ((s.π.app i).hom x).v t.p t.q t.hpq ≫ (T.map f).f t.q
        rw [Category.id_comp]
        have h := Cochain.congr_v (ConcreteCategory.congr_hom (s.w f) x) t.p t.q t.hpq
        change ((mapRight A (T.map f)).f n ((s.π.app i).hom x)).v t.p t.q t.hpq =
          ((s.π.app j).hom x).v t.p t.q t.hpq at h
        exact h.symm.trans
          (mapRight_f_v A (T.map f) n
            (show Cochain A (T.obj i) n from (s.π.app i).hom x) t.p t.q t.hpq) }

private def liftCochain (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x : s.pt) : Cochain A (limit T) n :=
  fun t => (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) t.q)
    (limit.isLimit T)).lift (tripletCone A T n s x t)

private theorem liftCochain_v_π (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x : s.pt) (j : J) (p q : ℤ) (hpq : p + n = q) :
    (liftCochain A T n s x).v p q hpq ≫ (limit.π T j).f q =
      ((s.π.app j).hom x).v p q hpq :=
  (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) q)
    (limit.isLimit T)).fac (tripletCone A T n s x ⟨p, q, hpq⟩) j

private theorem liftCochain_zero (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n)) :
    liftCochain A T n s (0 : s.pt) = 0 := by
  apply Cochain.ext
  intro p q hpq
  apply (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) q) (limit.isLimit T)).hom_ext
  intro j
  change (liftCochain A T n s 0).v p q hpq ≫ (limit.π T j).f q =
    (0 : Cochain A (limit T) n).v p q hpq ≫ (limit.π T j).f q
  rw [liftCochain_v_π]
  have hz : (s.π.app j).hom (0 : s.pt) = (0 : Cochain A (T.obj j) n) :=
    (s.π.app j).hom.map_zero
  rw [hz]
  change (0 : A.X p ⟶ (T.obj j).X q) =
    (0 : A.X p ⟶ (limit T).X q) ≫ (limit.π T j).f q
  exact (Category.zero_comp _).symm

private theorem liftCochain_add (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (x y : s.pt) :
    liftCochain A T n s (x + y) = liftCochain A T n s x + liftCochain A T n s y := by
  apply Cochain.ext
  intro p q hpq
  apply (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) q) (limit.isLimit T)).hom_ext
  intro j
  change (liftCochain A T n s (x + y)).v p q hpq ≫ (limit.π T j).f q =
    (liftCochain A T n s x + liftCochain A T n s y).v p q hpq ≫ (limit.π T j).f q
  rw [Cochain.add_v, Preadditive.add_comp,
    liftCochain_v_π, liftCochain_v_π, liftCochain_v_π]
  have ha : (s.π.app j).hom (x + y) =
      (show Cochain A (T.obj j) n from (s.π.app j).hom x) +
        (show Cochain A (T.obj j) n from (s.π.app j).hom y) :=
    (s.π.app j).hom.map_add x y
  rw [ha]
  rfl

private def liftDegree (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n)) :
    s.pt ⟶ (CochainComplex.HomComplex A (limit T)).X n :=
  AddCommGrpCat.ofHom
    { toFun := liftCochain A T n s
      map_zero' := liftCochain_zero A T n s
      map_add' := liftCochain_add A T n s }

private theorem liftDegree_fac (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (j : J) :
    liftDegree A T n s ≫ (mapRight A (limit.π T j)).f n = s.π.app j := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Cochain.ext
  intro p q hpq
  change ((mapRight A (limit.π T j)).f n (liftCochain A T n s x)).v p q hpq =
    ((s.π.app j).hom x).v p q hpq
  rw [mapRight_f_v, liftCochain_v_π]

private theorem liftDegree_unique (n : ℤ)
    (s : Cone ((T ⋙ functorRight A) ⋙ HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n))
    (m : s.pt ⟶ (CochainComplex.HomComplex A (limit T)).X n)
    (hm : ∀ j : J, m ≫ (mapRight A (limit.π T j)).f n = s.π.app j) :
    m = liftDegree A T n s := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro x
  apply Cochain.ext
  intro p q hpq
  apply (isLimitOfPreserves (HomologicalComplex.eval C (.up ℤ) q) (limit.isLimit T)).hom_ext
  intro j
  change (m.hom x).v p q hpq ≫ (limit.π T j).f q =
    (liftCochain A T n s x).v p q hpq ≫ (limit.π T j).f q
  rw [liftCochain_v_π]
  have h := Cochain.congr_v (ConcreteCategory.congr_hom (hm j) x) p q hpq
  change ((mapRight A (limit.π T j)).f n (m.hom x)).v p q hpq =
    ((s.π.app j).hom x).v p q hpq at h
  simpa only [mapRight_f_v] using h

private def isLimitDegree (n : ℤ) :
    IsLimit ((HomologicalComplex.eval AddCommGrpCat.{v} (.up ℤ) n).mapCone
      ((functorRight A).mapCone (limit.cone T))) where
  lift s := liftDegree A T n s
  fac s j := liftDegree_fac A T n s j
  uniq s m hm := liftDegree_unique A T n s m hm

private def isLimitMappedCone : IsLimit ((functorRight A).mapCone (limit.cone T)) :=
  HomologicalComplex.isLimitOfEval _ _ (fun n => isLimitDegree A T n)

/-- Fixed-source Hom complexes preserve the given limits, using the
original degreewise projections rather than a supplied comparison. -/
instance : PreservesLimit T (functorRight A) :=
  preservesLimit_of_preserves_limit_cone (limit.isLimit T) (isLimitMappedCone A T)

instance : PreservesLimitsOfShape J (functorRight A) where
  preservesLimit {K} := inferInstance

/-- The native preserved-limit comparison for fixed-source Hom complexes. -/
def limitIso : CochainComplex.HomComplex A (limit T) ≅ limit (T ⋙ functorRight A) :=
  preservesLimitIso (functorRight A) T

/-- The forward comparison retains each original diagram projection. -/
@[simp, reassoc]
theorem limitIso_hom_π (j : J) :
    (limitIso A T).hom ≫ limit.π (T ⋙ functorRight A) j = mapRight A (limit.π T j) :=
  preservesLimitIso_hom_π (functorRight A) T j

/-- The inverse comparison retains the same projections in the other direction. -/
@[simp, reassoc]
theorem limitIso_inv_π (j : J) :
    (limitIso A T).inv ≫ mapRight A (limit.π T j) = limit.π (T ⋙ functorRight A) j :=
  preservesLimitIso_inv_π (functorRight A) T j

/-- Naturality uses the original limit map and its actual postcomposition tower map. -/
@[reassoc]
theorem limitIso_naturality {T U : J ⥤ CochainComplex C ℤ} (η : T ⟶ U) :
    mapRight A (limMap η) ≫ (limitIso A U).hom =
      (limitIso A T).hom ≫ limMap (Functor.whiskerRight η (functorRight A)) := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, limitIso_hom_π, limMap_π, limitIso_hom_π_assoc]
  change (functorRight A).map (limMap η) ≫ (functorRight A).map (limit.π U j) =
    (functorRight A).map (limit.π T j) ≫ (functorRight A).map (η.app j)
  rw [← Functor.map_comp, limMap_π, Functor.map_comp]

end Limits

/-- A graded section of a cochain map acts on native cochains by
postcomposition in the target degree. -/
def gradedSection {X Y : CochainComplex C ℤ}
    (s : ∀ q : ℤ, Y.X q ⟶ X.X q) (n : ℤ) :
    (CochainComplex.HomComplex A Y).X n ⟶ (CochainComplex.HomComplex A X).X n :=
  AddCommGrpCat.ofHom
    { toFun := fun z => z.comp (Cochain.ofHoms s) (add_zero n)
      map_zero' := Cochain.zero_comp _ _
      map_add' := fun z z' => Cochain.add_comp z z' _ _ }

@[simp]
theorem gradedSection_v {X Y : CochainComplex C ℤ}
    (s : ∀ q : ℤ, Y.X q ⟶ X.X q) (n : ℤ) (z : Cochain A Y n)
    (p q : ℤ) (hpq : p + n = q) :
    ((gradedSection A s n).hom z).v p q hpq = z.v p q hpq ≫ s q := by
  change (z.comp (Cochain.ofHoms s) (add_zero n)).v p q hpq =
    z.v p q hpq ≫ s q
  simpa only [Cochain.ofHoms_v] using
    (Cochain.comp_zero_cochain_v z (Cochain.ofHoms s) p q hpq)

/-- The original degreewise section identity gives the actual degreewise
section identity on the Hom-complex map. -/
@[reassoc]
theorem gradedSection_comp_mapRight {X Y : CochainComplex C ℤ} (f : X ⟶ Y)
    (s : ∀ q : ℤ, Y.X q ⟶ X.X q) (hs : ∀ q : ℤ, s q ≫ f.f q = 𝟙 (Y.X q)) (n : ℤ) :
    gradedSection A s n ≫ (mapRight A f).f n = 𝟙 ((CochainComplex.HomComplex A Y).X n) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  apply Cochain.ext
  intro p q hpq
  change ((mapRight A f).f n ((gradedSection A s n).hom z)).v p q hpq = z.v p q hpq
  rw [mapRight_f_v, gradedSection_v, Category.assoc, hs, Category.comp_id]

/-- Graded successor sections of the original inverse tower give graded
sections of its actual Hom-complex successor maps. -/
theorem towerGradedSection_comp
    (T : ℕᵒᵖ ⥤ CochainComplex C ℤ)
    (s : ∀ p : ℕ, ∀ q : ℤ, (T.obj (Opposite.op p)).X q ⟶
      (T.obj (Opposite.op (p + 1))).X q)
    (hs : ∀ p : ℕ, ∀ q : ℤ,
      s p q ≫ (T.map (homOfLE (Nat.le_succ p)).op).f q = 𝟙 _) (p : ℕ) (n : ℤ) :
    gradedSection A (s p) n ≫
        ((T ⋙ functorRight A).map (homOfLE (Nat.le_succ p)).op).f n = 𝟙 _ :=
  gradedSection_comp_mapRight A _ (s p) (hs p) n

end CochainComplex.HomComplex
