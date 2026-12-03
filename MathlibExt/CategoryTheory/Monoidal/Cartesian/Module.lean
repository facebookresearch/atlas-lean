/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Adapted from `SyntheticGeometry/CategoryTheory/Monoidal/Cartesian/Module.lean`
and `SyntheticGeometry/FormalGeometry/InternalModule.lean`.
Author: @toskua.
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Module objects over internal rings

This file defines modules over ring objects in a Cartesian monoidal category. A module object is
an additive commutative group object equipped with a unital associative scalar action satisfying
the two distributivity laws. The bundled category has additive, scalar-compatible morphisms.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]
  [CartesianMonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- The internal scalar action distributes over vector addition iff it does so on all generalized
points. -/
lemma smul_add_iff (R X : C) [MonObj R] [AddMonObj X] [ModObj R X] :
    (R ◁ AddMonObj.add (X := X)) ≫ ModObj.smul (M := R) (X := X) =
      lift
          ((R ◁ fst X X) ≫ ModObj.smul (M := R) (X := X))
          ((R ◁ snd X X) ≫ ModObj.smul (M := R) (X := X)) ≫
        AddMonObj.add (X := X) ↔
      ∀ ⦃Z : C⦄ (a : Z ⟶ R) (x y : Z ⟶ X),
        a • (x + y) = a • x + a • y := by
  refine ⟨fun h _ a x y ↦ ?_, fun h ↦ ?_⟩
  · have := lift a (lift x y) ≫= h
    simp only [lift_whiskerLeft_assoc] at this
    simp only [Hom.smul_def, Hom.add_def, this, ← Category.assoc]
    cat_disch
  · replace h := h (fst R (X ⊗ X))
      (snd R (X ⊗ X) ≫ fst X X) (snd R (X ⊗ X) ≫ snd X X)
    simp only [Hom.smul_def, Hom.add_def] at h
    convert! h using 2
    · cat_disch
    · ext
      · simp only [lift_fst]
        congr 1
        cat_disch
      · simp only [lift_snd]
        congr 1
        cat_disch

omit [BraidedCategory C] in
/-- Addition of internal scalars distributes over their action iff it does so on all generalized
points. -/
lemma add_smul_iff (R X : C) [AddMonObj R] [AddMonObj X] [MonObj R] [ModObj R X] :
    (AddMonObj.add (X := R) ▷ X) ≫ ModObj.smul (M := R) (X := X) =
      lift
          ((fst R R ▷ X) ≫ ModObj.smul (M := R) (X := X))
          ((snd R R ▷ X) ≫ ModObj.smul (M := R) (X := X)) ≫
        AddMonObj.add (X := X) ↔
      ∀ ⦃Z : C⦄ (a b : Z ⟶ R) (x : Z ⟶ X),
        (a + b) • x = a • x + b • x := by
  refine ⟨fun h _ a b x ↦ ?_, fun h ↦ ?_⟩
  · have := lift (lift a b) x ≫= h
    simp only [lift_whiskerRight_assoc] at this
    simp only [Hom.smul_def, Hom.add_def, this, ← Category.assoc]
    cat_disch
  · replace h := h (fst (R ⊗ R) X ≫ fst R R)
      (fst (R ⊗ R) X ≫ snd R R) (snd (R ⊗ R) X)
    simp only [Hom.smul_def, Hom.add_def] at h
    convert! h using 2
    · cat_disch
    · ext
      · simp only [lift_fst]
        congr 1
        cat_disch
      · simp only [lift_snd]
        congr 1
        cat_disch

/-- An internal module over the ring object `R` is an additive commutative group object with a
unital associative scalar action satisfying both internal distributivity laws.
The native parent `AddGrpObj X` provides zero, addition and negation with the unit,
associativity and additive-inverse laws. `IsCommAddMonObj X` requires addition to commute.
The native parent `ModObj R X` provides the unital and associative `R`-action. The
additional
axioms `smul_add` and `add_smul` distribute that action over addition of vectors and of
scalars, respectively. -/
class ModuleObj (R X : C) [RingObj R]
    extends AddGrpObj X, IsCommAddMonObj X, ModObj R X where
  /-- Scalar multiplication distributes over addition of vectors. -/
  smul_add (R X) :
    (R ◁ AddMonObj.add (X := X)) ≫ ModObj.smul (M := R) (X := X) =
      lift
          ((R ◁ fst X X) ≫ ModObj.smul (M := R) (X := X))
          ((R ◁ snd X X) ≫ ModObj.smul (M := R) (X := X)) ≫
        AddMonObj.add (X := X)
  /-- Addition of scalars distributes over scalar multiplication. -/
  add_smul (R X) :
    (AddMonObj.add (X := R) ▷ X) ≫ ModObj.smul (M := R) (X := X) =
      lift
          ((fst R R ▷ X) ≫ ModObj.smul (M := R) (X := X))
          ((snd R R ▷ X) ≫ ModObj.smul (M := R) (X := X)) ≫
        AddMonObj.add (X := X)

attribute [instance] ModuleObj.toAddGrpObj ModuleObj.toIsCommAddMonObj
  ModuleObj.toModObj

namespace ModuleObj

variable {R M : C} [RingObj R] [ModuleObj R M]

/-- Generalized points of an internal module form an ordinary module over generalized points of
its internal scalar ring. -/
@[reducible]
noncomputable def Hom.module (X : C) : Module (X ⟶ R) (X ⟶ M) :=
  Module.ofMinimalAxioms
    (fun a x y ↦ (smul_add_iff R M).mp (ModuleObj.smul_add R M) a x y)
    (fun a b x ↦ (add_smul_iff R M).mp (ModuleObj.add_smul R M) a b x)
    (fun a b x ↦ mul_smul a b x)
    (fun x ↦ one_smul (X ⟶ R) x)

scoped[CategoryTheory.ModuleObj] attribute [instance] Hom.module

/-- The regular left module over an internal ring. Multiplication supplies its scalar action. -/
@[reducible]
def regular (R : C) [RingObj R] : ModuleObj R R where
  toAddGrpObj := inferInstance
  toIsCommAddMonObj := inferInstance
  toModObj := ModObj.regular R
  smul_add := RingObj.mul_add R
  add_smul := RingObj.add_mul R

end ModuleObj

/-- The property that a morphism of module objects preserves addition and scalar
multiplication. -/
class IsModuleObjHom (R : C) {M N : C} [RingObj R]
    [ModuleObj R M] [ModuleObj R N] (f : M ⟶ N)
    extends IsAddMonHom f, IsModHom R f

attribute [instance] IsModuleObjHom.toIsAddMonHom IsModuleObjHom.toIsModHom

namespace IsModuleObjHom

/-- Construct an internal linearity witness from addition and scalar multiplication on every
parameter object. Preservation of zero follows from addition and additive cancellation. -/
theorem ofPointLaws
    (R : C) {M N : C} [RingObj R] [ModuleObj R M] [ModuleObj R N]
    (f : M ⟶ N)
    (hadd : ∀ {X : C} (x y : X ⟶ M),
      (x + y) ≫ f = x ≫ f + y ≫ f)
    (hsmul : ∀ {X : C} (a : X ⟶ R) (x : X ⟶ M),
      (a • x) ≫ f = a • (x ≫ f)) :
    IsModuleObjHom R f where
  toIsAddMonHom :=
    { zero_hom := by
        have hzero : (0 : 𝟙_ C ⟶ M) ≫ f = (0 : 𝟙_ C ⟶ N) := by
          apply add_left_cancel (a := (0 : 𝟙_ C ⟶ M) ≫ f)
          simpa only [zero_add, add_zero] using (hadd (0 : 𝟙_ C ⟶ M) 0).symm
        simpa only [Hom.zero_def, toUnit_unit, Category.id_comp] using
          hzero
      add_hom := by
        have h := hadd (fst M M) (snd M M)
        simpa only [Hom.add_def, lift_fst_snd, Category.id_comp,
          lift_fst_comp_snd_comp] using h }
  toIsModHom :=
    { smul_hom := by
        change ModObj.smul (M := R) (X := M) ≫ f =
          (R ◁ f) ≫ ModObj.smul (M := R) (X := N)
        have h := hsmul (fst R M) (snd R M)
        have hlift : lift (fst R M) (snd R M ≫ f) = R ◁ f := by
          simpa only [lift_fst_snd, Category.id_comp] using
            (lift_whiskerLeft (fst R M) (snd R M) f).symm
        simpa only [Hom.smul_def, lift_fst_snd, Category.id_comp,
          hlift] using h }

end IsModuleObjHom

instance {R M : C} [RingObj R] [ModuleObj R M] :
    IsModuleObjHom R (𝟙 M) where

instance {R M N P : C} [RingObj R]
    [ModuleObj R M] [ModuleObj R N] [ModuleObj R P]
    (f : M ⟶ N) (g : N ⟶ P)
    [IsModuleObjHom R f] [IsModuleObjHom R g] :
    IsModuleObjHom R (f ≫ g) where

instance {R M N : C} [RingObj R] [ModuleObj R M] [ModuleObj R N]
    (e : M ≅ N) [IsModuleObjHom R e.hom] : IsModuleObjHom R e.inv where

/-- A bundled module object over a fixed internal ring. -/
structure ModuleObjCat (R : C) [RingObj R] where
  /-- The underlying object in the ambient Cartesian monoidal category. -/
  X : C
  [moduleObj : ModuleObj R X]

initialize_simps_projections ModuleObjCat (-moduleObj)

namespace ModuleObjCat

attribute [instance] moduleObj

variable {R : C} [RingObj R]

/-- A morphism of bundled module objects. -/
@[ext]
structure Hom (M N : ModuleObjCat R) where
  /-- The underlying ambient morphism. -/
  hom : M.X ⟶ N.X
  [isModuleObjHom : IsModuleObjHom R hom]

attribute [instance] Hom.isModuleObjHom

/-- Recover a bundled internal linear map from its ambient map and its laws on every
parameter object. -/
def Hom.ofPointLaws {M N : ModuleObjCat R} (f : M.X ⟶ N.X)
    (hadd : ∀ {A : C} (x y : A ⟶ M.X),
      (x + y) ≫ f = x ≫ f + y ≫ f)
    (hsmul : ∀ {A : C} (r : A ⟶ R) (x : A ⟶ M.X),
      (r • x) ≫ f = r • (x ≫ f)) : Hom M N :=
  letI := IsModuleObjHom.ofPointLaws R f hadd hsmul
  ⟨f⟩

@[simp]
lemma Hom.ofPointLaws_hom {M N : ModuleObjCat R} (f : M.X ⟶ N.X)
    (hadd : ∀ {A : C} (x y : A ⟶ M.X),
      (x + y) ≫ f = x ≫ f + y ≫ f)
    (hsmul : ∀ {A : C} (r : A ⟶ R) (x : A ⟶ M.X),
      (r • x) ≫ f = r • (x ≫ f)) :
    (Hom.ofPointLaws f hadd hsmul).hom = f := rfl

/-- The identity morphism of a bundled module object. -/
@[simps]
def Hom.id (M : ModuleObjCat R) : Hom M M where
  hom := 𝟙 M.X

/-- Composition of bundled module morphisms. -/
@[simps]
def Hom.comp {M N P : ModuleObjCat R} (f : Hom M N) (g : Hom N P) : Hom M P where
  hom := f.hom ≫ g.hom

/-- Bundled module objects over a fixed ring form a category. -/
instance : Category (ModuleObjCat R) where
  Hom M N := Hom M N
  id := Hom.id
  comp f g := Hom.comp f g

/-- Module morphisms are determined by their underlying ambient morphisms. -/
@[ext]
theorem hom_ext {M N : ModuleObjCat R} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (M : ModuleObjCat R) : (𝟙 M : M ⟶ M).hom = 𝟙 M.X :=
  rfl

@[simp]
theorem comp_hom {M N P : ModuleObjCat R} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

open scoped ModuleObj in
/-- An internal linear map acts linearly on generalized vectors over every parameter object. -/
@[simps]
def Hom.linearMap {M N : ModuleObjCat R} (f : M ⟶ N) (A : C) :
    (A ⟶ M.X) →ₗ[(A ⟶ R)] (A ⟶ N.X) where
  toFun := (· ≫ f.hom)
  map_add' x y := AddMonObj.add_comp x y f.hom
  map_smul' r x := IsModHom.map_smul f.hom r x

open scoped ModuleObj in
@[simp]
lemma Hom.linearMap_id (M : ModuleObjCat R) (A : C) :
    (𝟙 M : M ⟶ M).linearMap A = LinearMap.id := by
  ext x
  simp

open scoped ModuleObj in
@[simp]
lemma Hom.linearMap_comp {M N P : ModuleObjCat R} (f : M ⟶ N) (g : N ⟶ P) (A : C) :
    (f ≫ g).linearMap A = (g.linearMap A).comp (f.linearMap A) := by
  ext x
  simp

open scoped ModuleObj in
/-- The linear maps on generalized vectors commute with arbitrary reparameterization. -/
lemma Hom.linearMap_naturality {M N : ModuleObjCat R} (f : M ⟶ N)
    {A B : C} (q : A ⟶ B) (x : B ⟶ M.X) :
    f.linearMap A (q ≫ x) = q ≫ f.linearMap B x := by
  simp

/-- The scalar ring as a bundled module over itself. -/
def regular (R : C) [RingObj R] : ModuleObjCat R :=
  letI := ModuleObj.regular R
  ⟨R⟩

/-- Forget a bundled module object to its ambient carrier. -/
@[simps]
def forget (R : C) [RingObj R] : ModuleObjCat R ⥤ C where
  obj M := M.X
  map f := f.hom

instance forgetFaithful : (forget R).Faithful where
  map_injective h := hom_ext h

/-- An ambient inverse of an internal linear map is internal linear. Consequently the carrier
functor reflects isomorphisms without any limits or closedness hypotheses. -/
instance forgetReflectsIsomorphisms : (forget R).ReflectsIsomorphisms where
  reflects {M N} f h := by
    let : IsIso f.hom := h
    let e := asIso f.hom
    let : IsModuleObjHom R e.hom := by
      change IsModuleObjHom R f.hom
      infer_instance
    let g : N ⟶ M :=
      { hom := e.inv }
    refine ⟨⟨g, ?_, ?_⟩⟩
    · apply hom_ext
      change f.hom ≫ e.inv = 𝟙 M.X
      exact e.hom_inv_id
    · apply hom_ext
      change e.inv ≫ f.hom = 𝟙 N.X
      exact e.inv_hom_id

end ModuleObjCat

end CategoryTheory
