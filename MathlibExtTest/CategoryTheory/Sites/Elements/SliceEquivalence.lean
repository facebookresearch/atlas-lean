/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.Elements.SliceEquivalence

/-!
# Clients of the sheaf slice equivalence over a site of elements

The abstract clients use an arbitrary site, an arbitrary sheaf of types in an independent value
universe, the literal unit and counit components and both triangle identities. The last clients
use the topology in which every sieve covers, on any category with an object, and show that the
hypotheses on the base of `isSheaf_fiber_of_isSeparated` and `isSheaf_of_isSheaf_fiber` cannot be
dropped:

* the point `true` of the constant presheaf `Bool` has a sheaf as domain, but `Bool` is not
  separated and its fiber over `false` is empty, so the fibers do not form a sheaf; hence
  `isSheaf_fiber_of_isSeparated` needs a separated base;
* the fibers of the identity of a presheaf are one-element sets, so they form a sheaf for every
  topology. The constant presheaf `Bool` is not a sheaf, so `isSheaf_of_isSheaf_fiber` needs its
  sheaf hypothesis on the base; the empty presheaf is separated but not a sheaf, so that
  hypothesis cannot be weakened to separatedness.

The last client uses `isSheaf_of_isSheaf_fiber` itself: the fibers of the map from the constant
presheaf `Bool` to the terminal presheaf do not form a sheaf, because the theorem would glue them
into a sheaf with two distinct sections.
-/

set_option autoImplicit false

open CategoryTheory Opposite Functor.Elements

universe w v u

namespace ElementsSliceEquivalenceTests

section Presheaf

variable {C : Type u} [Category.{v} C] (A : Cᵒᵖ ⥤ Type w)

-- The presheaf-level equivalence, with independent universes.
example : Over A ≌ (A.Elementsᵒᵖᵒᵖ ⥤ Type w) := overEquivPresheaf A

example (M : Over A) : (overEquivPresheaf A).functor.obj M = unopUnop _ ⋙ fiber M :=
  overEquivPresheaf_functor_obj M

example (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w) :
    (overEquivPresheaf A).inverse.obj F = (totalFunctor A).obj (opOp _ ⋙ F) :=
  overEquivPresheaf_inverse_obj F

example (M : Over A) (U : A.Elementsᵒᵖ) :
    ((overEquivPresheaf A).functor.obj M).obj (op U) =
      {x : M.left.obj U.unop.obj // M.hom.app _ x = U.unop.val} :=
  rfl

example (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w) (X : Cᵒᵖ) :
    ((overEquivPresheaf A).inverse.obj F).left.obj X =
      ((a : A.obj X) × F.obj (op (op (A.elementsMk X a)))) :=
  rfl

example (M : Over A) (X : Cᵒᵖ) (x : M.left.obj X) :
    ((overEquivPresheaf A).unitIso.hom.app M).left.app X x = ⟨M.hom.app X x, x, rfl⟩ := by
  rw [overEquivPresheaf_unitIso_hom_app, isoTotalFiber_hom_left_app_apply]

example (M : Over A) (X : Cᵒᵖ) (z : (total (fiber M)).obj X) :
    ((overEquivPresheaf A).unitIso.inv.app M).left.app X z = z.2.1 := by
  rw [overEquivPresheaf_unitIso_inv_app, isoTotalFiber_inv_left_app_apply]

example (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w) (e : A.Elements) (s : F.obj (op (op e))) :
    ((overEquivPresheaf A).counitIso.inv.app F).app (op (op e)) s = ⟨⟨e.val, s⟩, rfl⟩ := by
  rw [overEquivPresheaf_counitIso_inv_app_app]
  rfl

example (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w) {X : Cᵒᵖ} (a : A.obj X)
    (s : F.obj (op (op (A.elementsMk X a)))) :
    ((overEquivPresheaf A).counitIso.hom.app F).app (op (op (A.elementsMk X a)))
      ⟨⟨a, s⟩, rfl⟩ = s := by
  rw [overEquivPresheaf_counitIso_hom_app_app]
  rfl

-- `simp` reads the counit components, and so composes them to the identity.
example (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w) (e : A.Elements) (s : F.obj (op (op e))) :
    ((overEquivPresheaf A).counitIso.hom.app F).app (op (op e))
      (((overEquivPresheaf A).counitIso.inv.app F).app (op (op e)) s) = s := by
  simp only [overEquivPresheaf_counitIso_hom_app_app, overEquivPresheaf_counitIso_inv_app_app]
  rfl

example (M : Over A) :
    (overEquivPresheaf A).functor.map ((overEquivPresheaf A).unitIso.hom.app M) ≫
      (overEquivPresheaf A).counitIso.hom.app ((overEquivPresheaf A).functor.obj M) = 𝟙 _ :=
  (overEquivPresheaf A).functor_unit_comp M

end Presheaf

section Sheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

-- Over a sheaf, sheaves of fibers glue to sheaves, in both directions.
example (A : Cᵒᵖ ⥤ Type w) (hA : Presieve.IsSheaf J A) (M : Over A)
    (hF : Presieve.IsSheaf (J.elements A) ((overEquivPresheaf A).functor.obj M)) :
    Presieve.IsSheaf J M.left :=
  isSheaf_of_isSheaf_fiber J hA M hF

example (A : Cᵒᵖ ⥤ Type w) (hA : Presieve.IsSheaf J A) (M : Over A) :
    Presieve.IsSheaf (J.elements A) ((overEquivPresheaf A).functor.obj M) ↔
      Presieve.IsSheaf J M.left :=
  isSheaf_fiber_iff J hA M

example (A : Cᵒᵖ ⥤ Type w) (hA : Presieve.IsSheaf J A) (F : A.Elementsᵒᵖᵒᵖ ⥤ Type w)
    (hF : Presieve.IsSheaf (J.elements A) F) :
    Presieve.IsSheaf J ((overEquivPresheaf A).inverse.obj F).left :=
  isSheaf_total J hA F hF

variable {J} (A : Sheaf J (Type w))

-- The sheaf-level equivalence, with independent universes.
example : Over A ≌ Sheaf (J.elements A.obj) (Type w) := Sheaf.overEquivElements A

example (M : Over A) :
    ((Sheaf.overEquivElements A).functor.obj M).obj =
      (overEquivPresheaf A.obj).functor.obj ((Over.post (sheafToPresheaf J (Type w))).obj M) :=
  Sheaf.overEquivElements_functor_obj_obj A M

example (M : Over A) (U : A.obj.Elementsᵒᵖ) :
    ((Sheaf.overEquivElements A).functor.obj M).obj.obj (op U) =
      {x : M.left.obj.obj U.unop.obj // M.hom.hom.app U.unop.obj x = U.unop.val} :=
  Sheaf.overEquivElements_functor_obj_obj_obj A M U

example (F : Sheaf (J.elements A.obj) (Type w)) (X : Cᵒᵖ) :
    ((Sheaf.overEquivElements A).inverse.obj F).left.obj.obj X =
      ((a : A.obj.obj X) × F.obj.obj (op (op (A.obj.elementsMk X a)))) :=
  Sheaf.overEquivElements_inverse_obj_left_obj_obj A F X

example (F : Sheaf (J.elements A.obj) (Type w)) (X : Cᵒᵖ)
    (z : ((Sheaf.overEquivElements A).inverse.obj F).left.obj.obj X) :
    ((Sheaf.overEquivElements A).inverse.obj F).hom.hom.app X z = z.1 := by
  rw [Sheaf.overEquivElements_inverse_obj_hom_hom]
  rfl

example (F : Sheaf (J.elements A.obj) (Type w)) :
    ((Sheaf.overEquivElements A).inverse.obj F).left.obj =
      ((overEquivPresheaf A.obj).inverse.obj F.obj).left :=
  Sheaf.overEquivElements_inverse_obj_left_obj A F

-- The unit and its inverse have the literal components `x ↦ ⟨M.hom x, x, rfl⟩` and
-- `⟨a, x⟩ ↦ x`.
example (M : Over A) (X : Cᵒᵖ) (x : M.left.obj.obj X) :
    ((Sheaf.overEquivElements A).unitIso.hom.app M).left.hom.app X x =
      ⟨M.hom.hom.app X x, x, rfl⟩ := by
  rw [Sheaf.overEquivElements_unitIso_hom_app_left_hom]
  rfl

example (M : Over A) (X : Cᵒᵖ)
    (z : ((Sheaf.overEquivElements A).inverse.obj
      ((Sheaf.overEquivElements A).functor.obj M)).left.obj.obj X) :
    ((Sheaf.overEquivElements A).unitIso.inv.app M).left.hom.app X z = z.2.1 := by
  rw [Sheaf.overEquivElements_unitIso_inv_app_left_hom]
  rfl

-- The counit and its inverse.
example (F : Sheaf (J.elements A.obj) (Type w)) (U : A.obj.Elementsᵒᵖ) (s : F.obj.obj (op U)) :
    ((Sheaf.overEquivElements A).counitIso.inv.app F).hom.app (op U) s =
      ⟨⟨U.unop.val, s⟩, rfl⟩ := by
  rw [Sheaf.overEquivElements_counitIso_inv_app_hom]
  rfl

example (F : Sheaf (J.elements A.obj) (Type w)) (U : A.obj.Elementsᵒᵖ) (s : F.obj.obj (op U)) :
    ((Sheaf.overEquivElements A).counitIso.hom.app F).hom.app (op U) ⟨⟨U.unop.val, s⟩, rfl⟩ =
      s := by
  rw [Sheaf.overEquivElements_counitIso_hom_app_hom]
  rfl

example (F : Sheaf (J.elements A.obj) (Type w)) (U : A.obj.Elementsᵒᵖ) (s : F.obj.obj (op U)) :
    ((Sheaf.overEquivElements A).counitIso.hom.app F).hom.app (op U)
      (((Sheaf.overEquivElements A).counitIso.inv.app F).hom.app (op U) s) = s := by
  simp only [Sheaf.overEquivElements_counitIso_hom_app_hom,
    Sheaf.overEquivElements_counitIso_inv_app_hom]
  rfl

-- A morphism over `A` acts on fibers by its components.
example {M N : Over A} (f : M ⟶ N) (U : A.obj.Elementsᵒᵖ)
    (x : ((Sheaf.overEquivElements A).functor.obj M).obj.obj (op U)) :
    (((Sheaf.overEquivElements A).functor.map f).hom.app (op U) x).1 =
      f.left.hom.app U.unop.obj x.1 :=
  rfl

-- Both triangle identities.
example (M : Over A) :
    (Sheaf.overEquivElements A).functor.map ((Sheaf.overEquivElements A).unitIso.hom.app M) ≫
        (Sheaf.overEquivElements A).counitIso.hom.app
          ((Sheaf.overEquivElements A).functor.obj M) = 𝟙 _ :=
  (Sheaf.overEquivElements A).functor_unit_comp M

example (F : Sheaf (J.elements A.obj) (Type w)) :
    (Sheaf.overEquivElements A).unitIso.hom.app ((Sheaf.overEquivElements A).inverse.obj F) ≫
        (Sheaf.overEquivElements A).inverse.map ((Sheaf.overEquivElements A).counitIso.hom.app F) =
      𝟙 _ :=
  (Sheaf.overEquivElements A).unit_inverse_comp F

end Sheaf

section Top

variable {C : Type u} [Category.{v} C]

/-- In the topology where every sieve covers, a sheaf of types has at most one section over every
object, because every section amalgamates the empty family. -/
private lemma eq_of_isSheaf_top {P : Cᵒᵖ ⥤ Type w}
    (h : Presieve.IsSheaf (⊤ : GrothendieckTopology C) P) (X : C) (t₁ t₂ : P.obj (op X)) :
    t₁ = t₂ :=
  (h (⊥ : Sieve X) GrothendieckTopology.top_covering).isSeparatedFor.ext fun _ _ hf ↦ hf.elim

/-- The terminal presheaf with values `PUnit`. -/
private abbrev unitPresheaf : Cᵒᵖ ⥤ Type w := (Functor.const Cᵒᵖ).obj PUnit

/-- The constant presheaf `Bool` over the terminal presheaf. -/
private abbrev boolOverUnit : Over (unitPresheaf (C := C)) :=
  Over.mk ((Functor.const Cᵒᵖ).map (TypeCat.ofHom fun _ : ULift Bool ↦ PUnit.unit))

private lemma isSheaf_unitPresheaf :
    Presieve.IsSheaf (⊤ : GrothendieckTopology C) (unitPresheaf : Cᵒᵖ ⥤ Type w) :=
  fun _ _ _ _ _ ↦ ⟨PUnit.unit, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The constant presheaf `Bool`. -/
private abbrev boolPresheaf : Cᵒᵖ ⥤ Type := (Functor.const Cᵒᵖ).obj Bool

/-- The point `true` of the constant presheaf `Bool`, as an object over it. -/
private abbrev trueOverBool : Over (boolPresheaf (C := C)) :=
  Over.mk ((Functor.const Cᵒᵖ).map (TypeCat.ofHom fun _ : PUnit ↦ true))

/-- The base `Bool` is not separated for `⊤`: its sections `true` and `false` agree on the empty
sieve. -/
private lemma not_isSeparated_boolPresheaf (X : C) :
    ¬ Presieve.IsSeparated (⊤ : GrothendieckTopology C) (boolPresheaf (C := C)) :=
  fun h ↦ Bool.noConfusion ((h (⊥ : Sieve X) GrothendieckTopology.top_covering).ext
    (t₁ := (true : Bool)) (t₂ := false) fun _ _ hf ↦ hf.elim)

-- The domain of `trueOverBool` is a sheaf, but its fiber presheaf is not: the empty sieve covers
-- the element `false` of `Bool`, and the fiber over `false` is empty.
example : Presieve.IsSheaf (⊤ : GrothendieckTopology C) (trueOverBool (C := C)).left :=
  isSheaf_unitPresheaf

private lemma not_isSheaf_fiber_trueOverBool (X : C) :
    ¬ Presieve.IsSheaf ((⊤ : GrothendieckTopology C).elements boolPresheaf)
      ((overEquivPresheaf boolPresheaf).functor.obj (trueOverBool (C := C))) := by
  intro h
  let U : (boolPresheaf (C := C)).Elementsᵒᵖ := op (boolPresheaf.elementsMk (op X) false)
  have hbot : (⊥ : Sieve U) ∈ (⊤ : GrothendieckTopology C).elements boolPresheaf U := by
    rw [GrothendieckTopology.mem_elements_iff]
    exact GrothendieckTopology.top_covering
  obtain ⟨t, -, -⟩ := h (⊥ : Sieve U) hbot (fun _ _ hf ↦ hf.elim)
    (fun _ _ _ _ _ _ _ h₁ _ _ ↦ h₁.elim)
  exact Bool.noConfusion t.2

-- Hence `isSheaf_fiber_of_isSeparated` fails without its separatedness hypothesis.
example (X : C) : ¬ ∀ (A : Cᵒᵖ ⥤ Type) (M : Over A),
    Presieve.IsSheaf (⊤ : GrothendieckTopology C) M.left →
      Presieve.IsSheaf ((⊤ : GrothendieckTopology C).elements A)
        ((overEquivPresheaf A).functor.obj M) :=
  fun h ↦ not_isSheaf_fiber_trueOverBool X (h _ _ isSheaf_unitPresheaf)

/-- Any two sections of the fibers of the identity of a presheaf agree. -/
private lemma fiber_id_ext (A : Cᵒᵖ ⥤ Type) {U : A.Elementsᵒᵖ}
    (y z : ((overEquivPresheaf A).functor.obj (Over.mk (𝟙 A))).obj (op U)) : y = z :=
  Subtype.ext (y.2.trans z.2.symm)

/-- For every topology, the fibers of the identity of a presheaf form a sheaf on its site of
elements: they are one-element sets. -/
private lemma isSheaf_fiber_id (J : GrothendieckTopology C) (A : Cᵒᵖ ⥤ Type) :
    Presieve.IsSheaf (J.elements A) ((overEquivPresheaf A).functor.obj (Over.mk (𝟙 A))) :=
  fun U _ _ _ _ ↦ ⟨⟨U.unop.val, rfl⟩, fun _ _ _ ↦ fiber_id_ext A _ _,
    fun _ _ ↦ fiber_id_ext A _ _⟩

-- Hence `isSheaf_of_isSheaf_fiber` fails without its sheaf hypothesis on the base: the fibers of
-- the identity of `Bool` form a sheaf for the element topology of `⊤`, but `Bool` is not even
-- separated.
example (X : C) : ¬ ∀ (A : Cᵒᵖ ⥤ Type) (M : Over A),
    Presieve.IsSheaf ((⊤ : GrothendieckTopology C).elements A)
        ((overEquivPresheaf A).functor.obj M) →
      Presieve.IsSheaf (⊤ : GrothendieckTopology C) M.left :=
  fun h ↦ not_isSeparated_boolPresheaf X
    (h boolPresheaf (Over.mk (𝟙 _)) (isSheaf_fiber_id ⊤ boolPresheaf)).isSeparated

/-- The empty presheaf. -/
private abbrev emptyPresheaf : Cᵒᵖ ⥤ Type := (Functor.const Cᵒᵖ).obj PEmpty

/-- The empty presheaf is separated for `⊤`: it has no sections. -/
private lemma isSeparated_emptyPresheaf :
    Presieve.IsSeparated (⊤ : GrothendieckTopology C) (emptyPresheaf (C := C)) :=
  fun _ _ _ _ t₁ ↦ PEmpty.elim t₁

/-- The empty presheaf is not a `⊤`-sheaf over a category with an object: the empty family on the
empty sieve has no amalgamation. -/
private lemma not_isSheaf_emptyPresheaf (X : C) :
    ¬ Presieve.IsSheaf (⊤ : GrothendieckTopology C) (emptyPresheaf (C := C)) := by
  intro h
  obtain ⟨t, -, -⟩ := h (⊥ : Sieve X) GrothendieckTopology.top_covering (fun _ _ hf ↦ hf.elim)
    (fun _ _ _ _ _ _ _ h₁ _ _ ↦ h₁.elim)
  exact PEmpty.elim t

-- Hence the sheaf hypothesis of `isSheaf_of_isSheaf_fiber` cannot be weakened to separatedness.
example (X : C) : ¬ ∀ (A : Cᵒᵖ ⥤ Type), Presieve.IsSeparated (⊤ : GrothendieckTopology C) A →
    ∀ M : Over A, Presieve.IsSheaf ((⊤ : GrothendieckTopology C).elements A)
        ((overEquivPresheaf A).functor.obj M) →
      Presieve.IsSheaf (⊤ : GrothendieckTopology C) M.left :=
  fun h ↦ not_isSheaf_emptyPresheaf X
    (h emptyPresheaf isSeparated_emptyPresheaf (Over.mk (𝟙 _)) (isSheaf_fiber_id ⊤ _))

-- The fibers of `Bool → PUnit` do not form a sheaf for the element topology of `⊤`: gluing them
-- with `isSheaf_of_isSheaf_fiber` would make `Bool` a `⊤`-sheaf, with two distinct sections.
example (X : C) : ¬ Presieve.IsSheaf ((⊤ : GrothendieckTopology C).elements unitPresheaf)
    ((overEquivPresheaf unitPresheaf).functor.obj (boolOverUnit (C := C))) := by
  intro h
  have hM : Presieve.IsSheaf (⊤ : GrothendieckTopology C)
      ((Functor.const Cᵒᵖ).obj (ULift Bool)) :=
    isSheaf_of_isSheaf_fiber ⊤ isSheaf_unitPresheaf _ h
  have key := eq_of_isSheaf_top hM X (ULift.up true) (ULift.up false)
  exact Bool.noConfusion (congrArg (fun t ↦ (t : ULift Bool).down) key)

end Top

end ElementsSliceEquivalenceTests
