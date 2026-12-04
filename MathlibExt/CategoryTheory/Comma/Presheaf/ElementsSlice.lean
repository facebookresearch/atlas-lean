/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Slices of a category of type-valued functors as families over elements

For a category `C` and a functor `A : C ⥤ Type w`, with the object and morphism universes of `C`
and the value universe `w` independent, this file constructs the equivalence

`Functor.Elements.overEquivalence A : Over A ≌ (A.Elements ⥤ Type w)`.

* Its functor sends `M : Over A` to the family of fibres `Functor.Elements.fibre M`, whose value
  at an element `(X, a)` is `{x : M.left.obj X // M.hom.app X x = a}`.
* Its inverse sends `N : A.Elements ⥤ Type w` to the dependent-sum functor
  `Functor.Elements.total N`, `X ↦ Σ a : A.obj X, N.obj (X, a)`, over `A` by the first
  projection `Functor.Elements.totalπ N`.

The unit at `M` sends `x : M.left.obj X` to `⟨M.hom.app X x, x, rfl⟩`, and its inverse sends
`⟨a, x⟩` to `x`. The inverse of the counit at `N` sends `n : N.obj (X, a)` to
`⟨⟨a, n⟩, rfl⟩`. No topology is involved.

For presheaves `A : Cᵒᵖ ⥤ Type v` valued in the morphism universe of `C`, Mathlib's
`overEquivPresheafCostructuredArrow` describes `Over A` through costructured arrows of the
Yoneda embedding.
-/

@[expose] public section

namespace CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] {A : C ⥤ Type w}

namespace Functor.Elements

/-- For `A : C ⥤ Type w` and `M : Over A`, the functor `A.Elements ⥤ Type w` of fibres of `M`.
It sends an element `(X, a)` to `{x : M.left.obj X // M.hom.app X x = a}` and an arrow
`f : (X, a) ⟶ (Y, b)` to `x ↦ M.left.map f.hom x`. -/
@[implicit_reducible]
def fibre (M : Over A) : A.Elements ⥤ Type w where
  obj e := {x : M.left.obj e.obj // M.hom.app e.obj x = e.val}
  map {e e'} f := ↾fun x ↦ ⟨M.left.map f.hom x.1, by
    rw [NatTrans.naturality_apply, x.2, f.map_val]⟩
  map_id e := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (M.left.map_id_apply e.obj x.1)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (M.left.map_comp_apply f.hom g.hom x.1)

/-- The fibre of `M : Over A` at an element `(X, a)` is `{x : M.left.obj X // M.hom.app X x = a}`.
-/
lemma fibre_obj (M : Over A) (e : A.Elements) :
    (fibre M).obj e = {x : M.left.obj e.obj // M.hom.app e.obj x = e.val} :=
  rfl

/-- The fibre map of `M : Over A` along `f : (X, a) ⟶ (Y, b)` acts by `M.left.map f.hom`. -/
@[simp]
lemma fibre_map_apply_coe (M : Over A) {e e' : A.Elements} (f : e ⟶ e')
    (x : (fibre M).obj e) : ((fibre M).map f x).1 = M.left.map f.hom x.1 :=
  rfl

/-- For `A : C ⥤ Type w`, the functor `Over A ⥤ (A.Elements ⥤ Type w)` sending `M` to
`fibre M` and `φ : M ⟶ M'` to the transformation whose component at `(X, a)` is
`x ↦ φ.left.app X x`. -/
@[implicit_reducible]
def fibreFunctor (A : C ⥤ Type w) : Over A ⥤ (A.Elements ⥤ Type w) where
  obj := fibre
  map {M M'} φ :=
    { app e := ↾fun x ↦ ⟨φ.left.app e.obj x.1,
        (congrArg (fun g ↦ g.app e.obj x.1) (Over.w φ)).trans x.2⟩
      naturality e e' f := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Subtype.ext
        change φ.left.app e'.obj (M.left.map f.hom x.1) =
          M'.left.map f.hom (φ.left.app e.obj x.1)
        exact NatTrans.naturality_apply φ.left f.hom x.1 }

/-- The functor `fibreFunctor A` sends `M : Over A` to `fibre M`. -/
lemma fibreFunctor_obj (M : Over A) : (fibreFunctor A).obj M = fibre M :=
  rfl

/-- The fibre transformation of `φ : M ⟶ M'` acts by `φ.left.app X` on the fibre at `(X, a)`. -/
@[simp]
lemma fibreFunctor_map_app_apply_coe {M M' : Over A} (φ : M ⟶ M') (e : A.Elements)
    (x : (fibre M).obj e) : (((fibreFunctor A).map φ).app e x).1 = φ.left.app e.obj x.1 :=
  rfl

variable (N : A.Elements ⥤ Type w)

/-- Two values of `N` restricted along arrows of `A.Elements` with a common source and the same
underlying arrow of `C` give the same element of `Σ b : A.obj Y, N.obj (Y, b)`. -/
lemma sigma_map_eq {e : A.Elements} {Y : C} {b₁ b₂ : A.obj Y}
    (f₁ : e ⟶ A.elementsMk Y b₁) (f₂ : e ⟶ A.elementsMk Y b₂) (h : f₁.hom = f₂.hom)
    (n : N.obj e) :
    (⟨b₁, N.map f₁ n⟩ : (b : A.obj Y) × N.obj (A.elementsMk Y b)) = ⟨b₂, N.map f₂ n⟩ := by
  obtain rfl : b₁ = b₂ :=
    f₁.map_val.symm.trans ((congrArg (fun g ↦ A.map g e.val) h).trans f₂.map_val)
  obtain rfl : f₁ = f₂ := hom_ext h
  rfl

/-- For `N : A.Elements ⥤ Type w`, the total functor `C ⥤ Type w`. It sends `X` to the dependent
sum `Σ a : A.obj X, N.obj (X, a)` and `f : X ⟶ Y` to
`⟨a, n⟩ ↦ ⟨A.map f a, N.map (homMk f rfl) n⟩`. -/
@[implicit_reducible]
def total : C ⥤ Type w where
  obj X := (a : A.obj X) × N.obj (A.elementsMk X a)
  map {X Y} f := ↾fun z ↦ ⟨A.map f z.1, N.map (homMk (x := A.elementsMk X z.1) f rfl) z.2⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, n⟩
    refine (sigma_map_eq N (homMk (x := A.elementsMk X a) (y := A.elementsMk X (A.map (𝟙 X) a))
      (𝟙 X) rfl) (𝟙 (A.elementsMk X a)) rfl n).trans ?_
    rw [N.map_id_apply]
    rfl
  map_comp {X Y Z} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, n⟩
    refine (sigma_map_eq N
      (homMk (x := A.elementsMk X a) (y := A.elementsMk Z (A.map (f ≫ g) a)) (f ≫ g) rfl)
      (homMk (x := A.elementsMk X a) (y := A.elementsMk Y (A.map f a)) f rfl ≫
        homMk (y := A.elementsMk Z (A.map g (A.map f a))) g rfl) rfl n).trans ?_
    rw [N.map_comp_apply]
    rfl

/-- The total functor sends `f : X ⟶ Y` to `⟨a, n⟩ ↦ ⟨A.map f a, N.map (homMk f rfl) n⟩`. -/
@[simp]
lemma total_map_apply {X Y : C} (f : X ⟶ Y) (a : A.obj X) (n : N.obj (A.elementsMk X a)) :
    (total N).map f ⟨a, n⟩ = ⟨A.map f a, N.map (homMk (x := A.elementsMk X a) f rfl) n⟩ :=
  rfl

/-- For `N : A.Elements ⥤ Type w`, the natural transformation `total N ⟶ A` whose component at
`X` is the first projection `⟨a, n⟩ ↦ a`. -/
@[implicit_reducible]
def totalπ : total N ⟶ A where
  app X := ↾fun z ↦ z.1

/-- The projection `totalπ N` sends `⟨a, n⟩` to `a`. -/
@[simp]
lemma totalπ_app_apply (X : C) (z : (total N).obj X) : (totalπ N).app X z = z.1 :=
  rfl

/-- For `A : C ⥤ Type w`, the functor `(A.Elements ⥤ Type w) ⥤ Over A` sending `N` to
`Over.mk (totalπ N)` and `τ : N ⟶ N'` to the morphism over `A` whose component at `X` is
`⟨a, n⟩ ↦ ⟨a, τ.app (X, a) n⟩`. -/
@[implicit_reducible]
def totalFunctor (A : C ⥤ Type w) : (A.Elements ⥤ Type w) ⥤ Over A where
  obj N := Over.mk (totalπ N)
  map {N N'} τ := Over.homMk
    { app X := ↾fun z ↦ ⟨z.1, τ.app _ z.2⟩
      naturality X Y f := by
        apply ConcreteCategory.hom_ext
        rintro ⟨a, n⟩
        exact congrArg (Sigma.mk (A.map f a))
          (τ.naturality_apply (homMk (x := A.elementsMk X a)
            (y := A.elementsMk Y (A.map f a)) f rfl) n) }

/-- The underlying functor of `(totalFunctor A).obj N` is `total N`. -/
lemma totalFunctor_obj_left : ((totalFunctor A).obj N).left = total N :=
  rfl

/-- The structure map of `(totalFunctor A).obj N` is `totalπ N`. -/
lemma totalFunctor_obj_hom : ((totalFunctor A).obj N).hom = totalπ N :=
  rfl

/-- The morphism `(totalFunctor A).map τ` sends `⟨a, n⟩` to `⟨a, τ.app (X, a) n⟩`. -/
@[simp]
lemma totalFunctor_map_left_app_apply {N' : A.Elements ⥤ Type w} (τ : N ⟶ N') (X : C)
    (z : (total N).obj X) :
    ((totalFunctor A).map τ).left.app X z = ⟨z.1, τ.app (A.elementsMk X z.1) z.2⟩ :=
  rfl

/-- For `M : Over A`, the isomorphism `M ≅ (totalFunctor A).obj (fibre M)` over `A` whose
component at `X` sends `x : M.left.obj X` to `⟨M.hom.app X x, x, rfl⟩`; its inverse sends
`⟨a, x⟩` to `x`. -/
def isoTotalFibre (M : Over A) : M ≅ (totalFunctor A).obj (fibre M) :=
  Over.isoMk
    (NatIso.ofComponents (fun X ↦ (Equiv.sigmaFiberEquiv (M.hom.app X)).symm.toIso)
      (fun f ↦ by
        apply ConcreteCategory.hom_ext
        intro x
        exact (Equiv.sigmaFiberEquiv _).injective rfl))

/-- The isomorphism `isoTotalFibre M` sends `x : M.left.obj X` to `⟨M.hom.app X x, x, rfl⟩`. -/
@[simp]
lemma isoTotalFibre_hom_left_app_apply (M : Over A) (X : C) (x : M.left.obj X) :
    (isoTotalFibre M).hom.left.app X x = ⟨M.hom.app X x, x, rfl⟩ :=
  rfl

/-- The inverse of `isoTotalFibre M` sends `⟨a, x⟩` to `x`. -/
@[simp]
lemma isoTotalFibre_inv_left_app_apply (M : Over A) (X : C) (z : (total (fibre M)).obj X) :
    (isoTotalFibre M).inv.left.app X z = z.2.1 :=
  rfl

/-- For `N : A.Elements ⥤ Type w`, the isomorphism `fibre ((totalFunctor A).obj N) ≅ N` whose
inverse has component `n ↦ ⟨⟨a, n⟩, rfl⟩` at `(X, a)`; the forward component sends
`⟨⟨a, n⟩, rfl⟩` to `n`. -/
def fibreTotalIso : fibre ((totalFunctor A).obj N) ≅ N :=
  (NatIso.ofComponents (fun e ↦ (Equiv.sigmaSubtype (β := fun a ↦
      N.obj (A.elementsMk e.obj a)) e.val).symm.toIso)
    (fun {e e'} f ↦ by
      apply ConcreteCategory.hom_ext
      intro n
      exact Subtype.ext (sigma_map_eq N f
        (homMk (x := A.elementsMk e.obj e.val) (y := A.elementsMk e'.obj (A.map f.hom e.val))
          f.hom rfl) rfl n))).symm

/-- The inverse of `fibreTotalIso N` sends `n : N.obj (X, a)` to `⟨⟨a, n⟩, rfl⟩`. -/
@[simp]
lemma fibreTotalIso_inv_app_apply (e : A.Elements) (n : N.obj e) :
    (fibreTotalIso N).inv.app e n = ⟨⟨e.val, n⟩, rfl⟩ :=
  rfl

/-- The isomorphism `fibreTotalIso N` sends `⟨⟨a, n⟩, rfl⟩` to `n`. -/
lemma fibreTotalIso_hom_app_apply {X : C} (a : A.obj X) (n : N.obj (A.elementsMk X a)) :
    (fibreTotalIso N).hom.app (A.elementsMk X a) ⟨⟨a, n⟩, rfl⟩ = n :=
  rfl

variable (A) in
/-- For `A : C ⥤ Type w`, the equivalence `Over A ≌ (A.Elements ⥤ Type w)` with functor
`fibreFunctor A`, inverse `totalFunctor A`, unit with components `isoTotalFibre M` and counit
with components `fibreTotalIso N`. The universes of objects and morphisms of `C` and the value
universe `w` are independent. -/
@[implicit_reducible]
def overEquivalence : Over A ≌ (A.Elements ⥤ Type w) where
  functor := fibreFunctor A
  inverse := totalFunctor A
  unitIso := NatIso.ofComponents isoTotalFibre
    (fun φ ↦ by
      apply Over.OverMorphism.ext
      apply NatTrans.ext
      funext X
      apply ConcreteCategory.hom_ext
      intro x
      exact (Equiv.sigmaFiberEquiv _).injective rfl)
  counitIso := (NatIso.ofComponents (fun N ↦ (fibreTotalIso N).symm)
    (fun τ ↦ by
      apply NatTrans.ext
      funext e
      apply ConcreteCategory.hom_ext
      intro n
      rfl)).symm
  functor_unitIso_comp M := by
    have h : (fibreFunctor A).map (isoTotalFibre M).hom = (fibreTotalIso (fibre M)).inv := by
      apply NatTrans.ext
      funext e
      apply ConcreteCategory.hom_ext
      intro x
      apply Subtype.ext
      exact (Equiv.sigmaFiberEquiv _).injective rfl
    change (fibreFunctor A).map (isoTotalFibre M).hom ≫ (fibreTotalIso (fibre M)).hom = 𝟙 _
    rw [h, Iso.inv_hom_id]

/-- The unit of `overEquivalence A` at `M` is `(isoTotalFibre M).hom`. -/
@[simp]
lemma overEquivalence_unitIso_hom_app (M : Over A) :
    (overEquivalence A).unitIso.hom.app M = (isoTotalFibre M).hom :=
  rfl

/-- The inverse of the unit of `overEquivalence A` at `M` is `(isoTotalFibre M).inv`. -/
@[simp]
lemma overEquivalence_unitIso_inv_app (M : Over A) :
    (overEquivalence A).unitIso.inv.app M = (isoTotalFibre M).inv :=
  rfl

/-- The counit of `overEquivalence A` at `N` is `(fibreTotalIso N).hom`. -/
@[simp]
lemma overEquivalence_counitIso_hom_app :
    (overEquivalence A).counitIso.hom.app N = (fibreTotalIso N).hom :=
  rfl

/-- The inverse of the counit of `overEquivalence A` at `N` is `(fibreTotalIso N).inv`. -/
@[simp]
lemma overEquivalence_counitIso_inv_app :
    (overEquivalence A).counitIso.inv.app N = (fibreTotalIso N).inv :=
  rfl

end Functor.Elements

end CategoryTheory
