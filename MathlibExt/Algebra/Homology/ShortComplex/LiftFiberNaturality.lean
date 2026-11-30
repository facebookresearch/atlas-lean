/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExtObstruction
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Naturality of actual lift and extension fibers

For a short complex S and a chosen map l₀:A→S₂, the fiber consists of
maps l:A→S₂ with l≫S.g=l₀≫S.g. A short-complex map φ:S→T sends l to
l≫φ₂. Precomposition by f:B→A is compatible with that transport.
Dually, a fiber of extensions r:S₂→A is pulled back along φ₂ and
pushed forward along a codomain map. These raw maps require only a
category with zero morphisms, independently of exactness or Ext.

The based fibers form functors on the native structured-arrow category
of the middle-term projection and its dual costructured-arrow category.
For short exact sequences in an abelian category, these maps preserve
the existing affine lift and extension coordinates. No new coordinate
construction or homology comparison is introduced.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C]

section Raw

variable [HasZeroMorphisms C] {S T U : ShortComplex C}

/-- In a category with zero morphisms, φ:S→T transports the actual fiber
over l₀≫S.g by l↦l≫φ₂. Its new base is l₀≫φ₂, and the fiber equation
follows from the native right square φ₂≫T.g=S.g≫φ₃. -/
def liftFiberMap (φ : S ⟶ T) {A : C} (l₀ : A ⟶ S.X₂) :
    {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g} →
      {l : A ⟶ T.X₂ // l ≫ T.g = (l₀ ≫ φ.τ₂) ≫ T.g} :=
  fun l => ⟨l.val ≫ φ.τ₂, by
    calc
      (l.val ≫ φ.τ₂) ≫ T.g = l.val ≫ (S.g ≫ φ.τ₃) := by
        rw [Category.assoc, φ.comm₂₃]
      _ = (l.val ≫ S.g) ≫ φ.τ₃ := (Category.assoc _ _ _).symm
      _ = (l₀ ≫ S.g) ≫ φ.τ₃ :=
        congrArg (fun f : A ⟶ S.X₃ => f ≫ φ.τ₃) l.property
      _ = (l₀ ≫ φ.τ₂) ≫ T.g := by
        rw [Category.assoc, Category.assoc, φ.comm₂₃]⟩

/-- The underlying transported lift is the literal composition l≫φ₂;
no exactness or lifting witness is an input. -/
@[simp]
theorem liftFiberMap_val (φ : S ⟶ T) {A : C} (l₀ : A ⟶ S.X₂)
    (l : {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g}) :
    (liftFiberMap φ l₀ l).val = l.val ≫ φ.τ₂ := rfl

/-- Precomposition by f:B→A sends a lift over l₀≫S.g to the actual
lift over (f≫l₀)≫S.g in a category with zero morphisms. -/
def liftFiberPrecomp {A B : C} (f : B ⟶ A) (l₀ : A ⟶ S.X₂) :
    {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g} →
      {l : B ⟶ S.X₂ // l ≫ S.g = (f ≫ l₀) ≫ S.g} :=
  fun l => ⟨f ≫ l.val, by
    rw [Category.assoc, l.property, ← Category.assoc]⟩

/-- The underlying precomposed lift is f≫l in the original category. -/
@[simp]
theorem liftFiberPrecomp_val {A B : C} (f : B ⟶ A) (l₀ : A ⟶ S.X₂)
    (l : {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g}) :
    (liftFiberPrecomp f l₀ l).val = f ≫ l.val := rfl

/-- For φ:S→T and a chosen r₀:T₂→A, precomposition by φ₂ transports
the actual extension fiber of T to that of S. The native left square
φ₁≫T.f=S.f≫φ₂ supplies the fiber condition. -/
def extensionFiberMap (φ : S ⟶ T) {A : C} (r₀ : T.X₂ ⟶ A) :
    {r : T.X₂ ⟶ A // T.f ≫ r = T.f ≫ r₀} →
      {r : S.X₂ ⟶ A // S.f ≫ r = S.f ≫ (φ.τ₂ ≫ r₀)} :=
  fun r => ⟨φ.τ₂ ≫ r.val, by
    calc
      S.f ≫ (φ.τ₂ ≫ r.val) = φ.τ₁ ≫ (T.f ≫ r.val) := by
        rw [← Category.assoc, ← φ.comm₁₂, Category.assoc]
      _ = φ.τ₁ ≫ (T.f ≫ r₀) :=
        congrArg (fun f : T.X₁ ⟶ A => φ.τ₁ ≫ f) r.property
      _ = S.f ≫ (φ.τ₂ ≫ r₀) := by
        rw [← Category.assoc, φ.comm₁₂, Category.assoc]⟩

/-- The underlying pulled-back extension is the composition φ₂≫r. -/
@[simp]
theorem extensionFiberMap_val (φ : S ⟶ T) {A : C} (r₀ : T.X₂ ⟶ A)
    (r : {r : T.X₂ ⟶ A // T.f ≫ r = T.f ≫ r₀}) :
    (extensionFiberMap φ r₀ r).val = φ.τ₂ ≫ r.val := rfl

/-- Postcomposition by f:A→B sends the actual extension fiber over
S.f≫r₀ to the fiber over S.f≫(r₀≫f), with no exactness hypothesis. -/
def extensionFiberPostcomp {A B : C} (f : A ⟶ B) (r₀ : S.X₂ ⟶ A) :
    {r : S.X₂ ⟶ A // S.f ≫ r = S.f ≫ r₀} →
      {r : S.X₂ ⟶ B // S.f ≫ r = S.f ≫ (r₀ ≫ f)} :=
  fun r => ⟨r.val ≫ f, by
    rw [← Category.assoc, r.property, Category.assoc]⟩

/-- The underlying pushed-forward extension is the composition r≫f. -/
@[simp]
theorem extensionFiberPostcomp_val {A B : C} (f : A ⟶ B) (r₀ : S.X₂ ⟶ A)
    (r : {r : S.X₂ ⟶ A // S.f ≫ r = S.f ≫ r₀}) :
    (extensionFiberPostcomp f r₀ r).val = r.val ≫ f := rfl

/-- Sequence-map transport and domain precomposition give the same
actual lift. The equality is associativity, and requires no output square. -/
theorem liftFiberMap_precomp (φ : S ⟶ T) {A B : C} (f : B ⟶ A)
    (l₀ : A ⟶ S.X₂) (l : {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g}) :
    (liftFiberPrecomp f (l₀ ≫ φ.τ₂) (liftFiberMap φ l₀ l)).val =
      (liftFiberMap φ (f ≫ l₀) (liftFiberPrecomp f l₀ l)).val :=
  (Category.assoc f l.val φ.τ₂).symm

/-- Sequence-map pullback and codomain postcomposition give the same
actual extension, in any category with zero morphisms. -/
theorem extensionFiberMap_postcomp (φ : S ⟶ T) {A B : C} (f : A ⟶ B)
    (r₀ : T.X₂ ⟶ A) (r : {r : T.X₂ ⟶ A // T.f ≫ r = T.f ≫ r₀}) :
    (extensionFiberPostcomp f (φ.τ₂ ≫ r₀) (extensionFiberMap φ r₀ r)).val =
      (extensionFiberMap φ (r₀ ≫ f) (extensionFiberPostcomp f r₀ r)).val :=
  Category.assoc φ.τ₂ r.val f

/-- For fixed A, based lift fibers form a functor on the native
structured-arrow category A→S₂ of the middle-term projection.
Its morphism map is composition by the actual short-complex component φ₂.
The object, Hom and target-fiber universes are not identified. -/
def liftFiberFunctor (A : C) :
    StructuredArrow A (π₂ : ShortComplex C ⥤ C) ⥤ Type v where
  obj X := {l : A ⟶ X.right.X₂ // l ≫ X.right.g = X.hom ≫ X.right.g}
  map {X Y} f l :=
    ⟨(liftFiberMap f.right X.hom l).val,
      (liftFiberMap f.right X.hom l).property.trans
        (congrArg (fun g : A ⟶ Y.right.X₂ => g ≫ Y.right.g) (StructuredArrow.w f))⟩
  map_id X := by
    funext l
    apply Subtype.ext
    change l.val ≫ 𝟙 X.right.X₂ = l.val
    exact Category.comp_id _
  map_comp {X Y Z} f g := by
    funext l
    apply Subtype.ext
    change l.val ≫ (f.right.τ₂ ≫ g.right.τ₂) =
      (l.val ≫ f.right.τ₂) ≫ g.right.τ₂
    exact (Category.assoc _ _ _).symm

/-- For fixed A, based extension fibers form a contravariant functor on
the native costructured-arrow category S₂→A of the middle-term projection.
The morphism map is precomposition by φ₂, with no exactness or Ext input. -/
def extensionFiberFunctor (A : C) :
    (CostructuredArrow (π₂ : ShortComplex C ⥤ C) A)ᵒᵖ ⥤ Type v where
  obj X := {r : (unop X).left.X₂ ⟶ A //
    (unop X).left.f ≫ r = (unop X).left.f ≫ (unop X).hom}
  map {X Y} f r :=
    ⟨(extensionFiberMap f.unop.left (unop X).hom r).val,
      (extensionFiberMap f.unop.left (unop X).hom r).property.trans
        (congrArg (fun g : (unop Y).left.X₂ ⟶ A => (unop Y).left.f ≫ g)
          (CostructuredArrow.w f.unop))⟩
  map_id X := by
    funext r
    apply Subtype.ext
    change 𝟙 (unop X).left.X₂ ≫ r.val = r.val
    exact Category.id_comp _
  map_comp {X Y Z} f g := by
    funext r
    apply Subtype.ext
    change (g.unop.left.τ₂ ≫ f.unop.left.τ₂) ≫ r.val =
      g.unop.left.τ₂ ≫ (f.unop.left.τ₂ ≫ r.val)
    exact Category.assoc _ _ _

end Raw

namespace ShortExact

section Coordinates

variable [Abelian C] {S T : ShortComplex C}

/-- A map of short exact sequences in abelian C carries a lift coordinate
a:A→S₁ to a≫φ₁, with the chosen base l₀ transported to l₀≫φ₂. -/
theorem liftEquiv_naturality_val (φ : S ⟶ T) (hS : S.ShortExact) (hT : T.ShortExact)
    {A : C} (l₀ : A ⟶ S.X₂) (a : A ⟶ S.X₁) :
    (liftFiberMap φ l₀ (liftEquiv hS l₀ a)).val =
      (liftEquiv hT (l₀ ≫ φ.τ₂) (a ≫ φ.τ₁)).val := by
  simp only [liftFiberMap_val, liftEquiv_val, Preadditive.add_comp,
    Category.assoc, φ.comm₁₂]

/-- The inverse lift coordinate of the transported actual map is the
source coordinate followed by φ₁. Exactness and the target monomorphism
supply uniqueness; no Ext or chosen-coordinate certificate is required. -/
theorem liftEquiv_naturality_coordinate (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) {A : C} (l₀ : A ⟶ S.X₂)
    (l : {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g}) :
    (liftEquiv hT (l₀ ≫ φ.τ₂)).symm (liftFiberMap φ l₀ l) =
      (liftEquiv hS l₀).symm l ≫ φ.τ₁ := by
  letI := hT.mono_f
  apply (cancel_mono T.f).1
  rw [liftEquiv_symm_comp_f, liftFiberMap_val, Category.assoc,
    φ.comm₁₂, ← Category.assoc, liftEquiv_symm_comp_f, Preadditive.sub_comp]

/-- Domain precomposition by f:B→A carries an affine lift coordinate
a:A→S₁ to f≫a, while transporting its actual base map to f≫l₀. -/
theorem liftEquiv_precomp_val (hS : S.ShortExact) {A B : C} (f : B ⟶ A)
    (l₀ : A ⟶ S.X₂) (a : A ⟶ S.X₁) :
    (liftFiberPrecomp f l₀ (liftEquiv hS l₀ a)).val =
      (liftEquiv hS (f ≫ l₀) (f ≫ a)).val := by
  simp only [liftFiberPrecomp_val, liftEquiv_val, Preadditive.comp_add, Category.assoc]

/-- The inverse coordinate of a precomposed actual lift is f followed
by its original coordinate, by the native exact factorization through S.f. -/
theorem liftEquiv_precomp_coordinate (hS : S.ShortExact) {A B : C}
    (f : B ⟶ A) (l₀ : A ⟶ S.X₂)
    (l : {l : A ⟶ S.X₂ // l ≫ S.g = l₀ ≫ S.g}) :
    (liftEquiv hS (f ≫ l₀)).symm (liftFiberPrecomp f l₀ l) =
      f ≫ (liftEquiv hS l₀).symm l := by
  letI := hS.mono_f
  apply (cancel_mono S.f).1
  rw [liftEquiv_symm_comp_f, liftFiberPrecomp_val, Category.assoc,
    liftEquiv_symm_comp_f, Preadditive.comp_sub]

/-- Pullback of an actual extension along φ:S→T sends the affine
coordinate a:T₃→A to φ₃≫a, with base φ₂≫r₀, for short exact sequences
in an abelian category. -/
theorem extensionEquiv_naturality_val (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) {A : C}
    (r₀ : T.X₂ ⟶ A) (a : T.X₃ ⟶ A) :
    (extensionFiberMap φ r₀ (extensionEquiv hT r₀ a)).val =
      (extensionEquiv hS (φ.τ₂ ≫ r₀) (φ.τ₃ ≫ a)).val := by
  simp only [extensionFiberMap_val, extensionEquiv_val, Preadditive.comp_add,
    Category.assoc, φ.comm₂₃_assoc]

/-- The inverse coordinate of the pulled-back extension is φ₃ followed
by the original coordinate. The source epimorphism and exact descent prove it. -/
theorem extensionEquiv_naturality_coordinate (φ : S ⟶ T)
    (hS : S.ShortExact) (hT : T.ShortExact) {A : C} (r₀ : T.X₂ ⟶ A)
    (r : {r : T.X₂ ⟶ A // T.f ≫ r = T.f ≫ r₀}) :
    (extensionEquiv hS (φ.τ₂ ≫ r₀)).symm (extensionFiberMap φ r₀ r) =
      φ.τ₃ ≫ (extensionEquiv hT r₀).symm r := by
  letI := hS.epi_g
  apply (cancel_epi S.g).1
  rw [g_comp_extensionEquiv_symm, extensionFiberMap_val, ← Category.assoc,
    ← φ.comm₂₃, Category.assoc, g_comp_extensionEquiv_symm, Preadditive.comp_sub]

/-- Codomain postcomposition carries an extension coordinate a:S₃→A
to a≫f and its chosen base r₀:S₂→A to r₀≫f, for S short exact in abelian C. -/
theorem extensionEquiv_postcomp_val (hS : S.ShortExact) {A B : C}
    (f : A ⟶ B) (r₀ : S.X₂ ⟶ A) (a : S.X₃ ⟶ A) :
    (extensionFiberPostcomp f r₀ (extensionEquiv hS r₀ a)).val =
      (extensionEquiv hS (r₀ ≫ f) (a ≫ f)).val := by
  simp only [extensionFiberPostcomp_val, extensionEquiv_val,
    Preadditive.add_comp, Category.assoc]

/-- The inverse coordinate of an actual extension followed by f is its
original coordinate followed by f. The native epimorphism S.g gives uniqueness. -/
theorem extensionEquiv_postcomp_coordinate (hS : S.ShortExact) {A B : C}
    (f : A ⟶ B) (r₀ : S.X₂ ⟶ A)
    (r : {r : S.X₂ ⟶ A // S.f ≫ r = S.f ≫ r₀}) :
    (extensionEquiv hS (r₀ ≫ f)).symm (extensionFiberPostcomp f r₀ r) =
      (extensionEquiv hS r₀).symm r ≫ f := by
  letI := hS.epi_g
  apply (cancel_epi S.g).1
  rw [g_comp_extensionEquiv_symm, extensionFiberPostcomp_val, ← Category.assoc,
    g_comp_extensionEquiv_symm, Preadditive.sub_comp]

end Coordinates

end ShortExact

end CategoryTheory.ShortComplex
