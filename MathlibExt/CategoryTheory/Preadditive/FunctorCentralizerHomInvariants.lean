/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Ring.CentralizerTransport
public import MathlibExt.CategoryTheory.Preadditive.FunctorEnd

/-!
# Semilinear transport of fixed and annihilated hom groups

Let \(C,D\) be preadditive categories, \(F:C\to D\) an additive functor,
\(X,Y\in C\), and \(a\in\operatorname{End}_C(Y)\). The centralizer \(C(a)\)
acts on \(\operatorname{Hom}_C(X,Y)\) by native postcomposition. The fixed
and annihilated subgroups of \(a\) are submodules over this coefficient ring.
The original map \(x\mapsto F(x)\) is semilinear for
\(C(a)\to C(F(a))\), and restricts to both invariant submodules.

Faithfulness of \(F\) reflects the two membership conditions and makes these
maps injective. Mere additivity gives preservation. All object and morphism
universes of \(C,D\) are independent; no exactness assumption is used.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace CategoryTheory

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]

namespace Functor

/-- **An additive functor maps the original endomorphism centralizer.**
For \(F:C\to D\) and \(a\in\operatorname{End}_C(Y)\), this is the restriction
of the canonical endomorphism-ring map to \(C(a)\to C(F(a))\).

Source: derived here. -/
def mapCentralizer (F : C ⥤ D) [F.Additive] {Y : C} (a : End Y) :
    Subring.centralizer ({a} : Set (End Y)) →+*
      Subring.centralizer ({F.mapEndRingHom Y a} : Set (End (F.obj Y))) :=
  RingHom.centralizerTransport (F.mapEndRingHom Y) a

/-- **The transported coefficient has its original mapped morphism.**
For \(z\in C(a)\), the underlying arrow of \(F_*(z)\) is \(F(z)\).

Source: derived here. -/
@[simp]
theorem mapCentralizer_asHom (F : C ⥤ D) [F.Additive] {Y : C} (a : End Y)
    (z : Subring.centralizer ({a} : Set (End Y))) :
    ((F.mapCentralizer a z : End (F.obj Y))).asHom = F.map z.val.asHom := rfl

end Functor

namespace CentralizerHom

variable {X Y : C} (a : End Y)

instance coefficientModule :
    Module (Subring.centralizer ({a} : Set (End Y))) (X ⟶ Y) :=
  Module.compHom _ (Subring.centralizer ({a} : Set (End Y))).subtype

private lemma coefficient_comm (z : Subring.centralizer ({a} : Set (End Y))) :
    z.val.asHom ≫ a.asHom = a.asHom ≫ z.val.asHom := by
  have h := congrArg End.asHom
    ((Subring.mem_centralizer_iff.mp z.property) a (by simp))
  exact h

/-- **The fixed hom group is a submodule over the original centralizer.**
For \(a\in\operatorname{End}_C(Y)\), this consists of arrows \(x:X\to Y\)
with \(x\gg a=x\). A coefficient commuting with \(a\) preserves this equation.

Source: derived here. -/
def fixed : Submodule (Subring.centralizer ({a} : Set (End Y))) (X ⟶ Y) where
  carrier := {x | x ≫ a.asHom = x}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y) ≫ a.asHom = x + y
    rw [Preadditive.add_comp, hx, hy]
  smul_mem' := by
    intro z x hx
    change (x ≫ z.val.asHom) ≫ a.asHom = x ≫ z.val.asHom
    rw [Category.assoc, coefficient_comm a z, ← Category.assoc, hx]

/-- **The annihilated hom group is a submodule over the original centralizer.**
For \(a\in\operatorname{End}_C(Y)\), this consists of arrows \(x:X\to Y\)
with \(x\gg a=0\), using the native zero morphism of the preadditive category.

Source: derived here. -/
def annihilated : Submodule (Subring.centralizer ({a} : Set (End Y))) (X ⟶ Y) where
  carrier := {x | x ≫ a.asHom = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x + y) ≫ a.asHom = 0
    rw [Preadditive.add_comp, hx, hy, add_zero]
  smul_mem' := by
    intro z x hx
    change (x ≫ z.val.asHom) ≫ a.asHom = 0
    rw [Category.assoc, coefficient_comm a z, ← Category.assoc, hx]
    exact Limits.zero_comp

/-- **Fixed membership is the original arrow equation.**
An arrow \(x:X\to Y\) belongs to the fixed submodule exactly when \(x\gg a=x\).

Source: derived here. -/
@[simp]
theorem mem_fixed (x : X ⟶ Y) : x ∈ fixed a ↔ x ≫ a.asHom = x := Iff.rfl

/-- **Annihilated membership is the original zero equation.**
An arrow \(x:X\to Y\) belongs to the annihilated submodule exactly when \(x\gg a=0\).

Source: derived here. -/
@[simp]
theorem mem_annihilated (x : X ⟶ Y) : x ∈ annihilated a ↔ x ≫ a.asHom = 0 := Iff.rfl

variable (F : C ⥤ D) [F.Additive]

/-- **The original hom-group map is centralizer-semilinear.**
For additive \(F\), the map \(x\mapsto F(x)\) intertwines native
postcomposition through \(C(a)\to C(F(a))\).

Source: derived here. -/
def map : (X ⟶ Y) →ₛₗ[F.mapCentralizer a] (F.obj X ⟶ F.obj Y) where
  toFun := F.map
  map_add' _ _ := F.map_add
  map_smul' z x := by
    change F.map (x ≫ z.val.asHom) =
      F.map x ≫ (F.mapCentralizer a z : End (F.obj Y)).asHom
    rw [Functor.mapCentralizer_asHom, F.map_comp]

/-- **The semilinear hom-group map retains the given functor map.**
For every arrow \(x:X\to Y\), its image is literally \(F(x)\).

Source: derived here. -/
@[simp]
theorem map_apply (x : X ⟶ Y) : map a F x = F.map x := rfl

/-- **An additive functor preserves fixed arrows.**
If \(x\gg a=x\), then \(F(x)\gg F(a)=F(x)\).

Source: derived here. -/
theorem map_mem_fixed (x : X ⟶ Y) (hx : x ∈ fixed a) :
    map a F x ∈ fixed (F.mapEndRingHom Y a) := by
  change F.map x ≫ F.map a.asHom = F.map x
  rw [← F.map_comp, hx]

/-- **An additive functor preserves annihilated arrows.**
If \(x\gg a=0\), then \(F(x)\gg F(a)=0\).

Source: derived here. -/
theorem map_mem_annihilated (x : X ⟶ Y) (hx : x ∈ annihilated a) :
    map a F x ∈ annihilated (F.mapEndRingHom Y a) := by
  change F.map x ≫ F.map a.asHom = 0
  rw [← F.map_comp, hx, F.map_zero]

/-- **The fixed-submodule map is semilinear for the transported centralizer.**
Additive \(F\) maps the original fixed submodule into the fixed submodule of \(F(a)\).

Source: derived here. -/
def fixedMap : fixed a →ₛₗ[F.mapCentralizer a] fixed (F.mapEndRingHom Y a) where
  toFun x := ⟨map a F x, map_mem_fixed a F x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact (map a F).map_add x y
  map_smul' z x := by
    apply Subtype.ext
    exact (map a F).map_smulₛₗ z x

/-- **The annihilated-submodule map is semilinear for the transported centralizer.**
Additive \(F\) maps the original annihilated submodule into that of \(F(a)\).

Source: derived here. -/
def annihilatedMap :
    annihilated a →ₛₗ[F.mapCentralizer a] annihilated (F.mapEndRingHom Y a) where
  toFun x := ⟨map a F x, map_mem_annihilated a F x x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact (map a F).map_add x y
  map_smul' z x := by
    apply Subtype.ext
    exact (map a F).map_smulₛₗ z x

/-- **Faithful additive functors reflect fixed membership.**
Under faithfulness, \(F(x)\gg F(a)=F(x)\) implies the original equality \(x\gg a=x\).

Source: derived here. -/
theorem map_mem_fixed_iff [F.Faithful] (x : X ⟶ Y) :
    map a F x ∈ fixed (F.mapEndRingHom Y a) ↔ x ∈ fixed a := by
  constructor
  · intro hx
    change x ≫ a.asHom = x
    change F.map x ≫ F.map a.asHom = F.map x at hx
    apply F.map_injective
    simpa only [F.map_comp] using hx
  · exact map_mem_fixed a F x

/-- **Faithful additive functors reflect annihilated membership.**
Under faithfulness, \(F(x)\gg F(a)=0\) implies \(x\gg a=0\).

Source: derived here. -/
theorem map_mem_annihilated_iff [F.Faithful] (x : X ⟶ Y) :
    map a F x ∈ annihilated (F.mapEndRingHom Y a) ↔ x ∈ annihilated a := by
  constructor
  · intro hx
    change x ≫ a.asHom = 0
    change F.map x ≫ F.map a.asHom = 0 at hx
    apply F.map_injective
    simpa only [F.map_comp, F.map_zero] using hx
  · exact map_mem_annihilated a F x

/-- **The fixed-submodule transport is injective under faithfulness.**
Equal images of fixed arrows under faithful \(F\) have equal original arrows.

Source: derived here. -/
theorem fixedMap_injective [F.Faithful] : Function.Injective (fixedMap a F) := by
  intro x y h
  apply Subtype.ext
  apply F.map_injective
  exact congrArg Subtype.val h

/-- **The annihilated-submodule transport is injective under faithfulness.**
Equal images of annihilated arrows under faithful \(F\) have equal original arrows.

Source: derived here. -/
theorem annihilatedMap_injective [F.Faithful] :
    Function.Injective (annihilatedMap a F) := by
  intro x y h
  apply Subtype.ext
  apply F.map_injective
  exact congrArg Subtype.val h

end CentralizerHom

end CategoryTheory
