/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

/-!
# Module-valued functor on actual coefficient obstruction diagrams

The already-proved quotient coefficient module at each actual ring
representation supplies a `ModuleCat A` object. An original intertwining
diagram map is linear by the published coefficient square. Native identity
and composition are those of the original additive quotient functor.

No desired module-valued quotient or comparison isomorphism is a premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian.Ext.KernelObstructionDiagram

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)

/-- **The actual original quotient coefficient module gives its module-category object.**
For ring `A`, original coefficient diagram `S`, source retract `r`, and degree `m`,
the object is \(Q_r^m(S.diagram)\) with action induced by the actual `S.coefficient`.

Source: the published original quotient coefficient module laws.
-/
def coefficientObject (S : CoefficientObstructionDiagram C A) (m : ℕ) : ModuleCat.{w} A :=
  letI := quotientModule r S.diagram S.coefficient m
  ModuleCat.of A ((quotientFunctor r m).obj S.diagram)

/-- **The original coefficient diagram map induces the actual linear quotient map.**
For original `f:S→T`, the underlying additive map is \(Q_r^m(f.map)\).
Linearity uses the original coefficient intertwining equation `f.commute`.

Source: the actual module scalar square proved for original quotient maps.
-/
def coefficientMap {S T : CoefficientObstructionDiagram C A} (f : S ⟶ T) (m : ℕ) :
    coefficientObject r S m ⟶ coefficientObject r T m :=
  ModuleCat.ofHom
    { ((quotientFunctor r m).map f.map).hom with
      map_smul' := fun a z => quotientCoefficient_intertwining r S.coefficient T.coefficient
        (RingHom.id A) f.map f.commute m a z }

/-- **The actual coefficient modules form a functor on original intertwining diagram maps.**
For a fixed source retract `r` and degree `m`,
\(S\mapsto Q_r^m(S.diagram)\) is module-valued over the original coefficient ring `A`.

Source: the actual quotient module objects and original native map identity/composition.
-/
def coefficientFunctor (m : ℕ) : CoefficientObstructionDiagram C A ⥤ ModuleCat.{w} A where
  obj S := coefficientObject r S m
  map f := coefficientMap r f m
  map_id S := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((quotientFunctor r m).map (𝟙 S.diagram)).hom z = z
    rw [Functor.map_id] <;> rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((quotientFunctor r m).map (f.map ≫ g.map)).hom z =
      ((quotientFunctor r m).map g.map).hom (((quotientFunctor r m).map f.map).hom z)
    rw [Functor.map_comp] <;> rfl

/-- **The actual module-valued coefficient quotient preserves addition of original maps.**
For compatible `f,g:S→T`, \(Q_r^m(f+g)=Q_r^m(f)+Q_r^m(g)\).
The assertion follows from the published additive quotient functor on the original diagrams.

Source: the actual original-map addition and native additive quotient functor.
-/
instance (m : ℕ) : (coefficientFunctor (A := A) r m).Additive where
  map_add {S T} {f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change ((quotientFunctor r m).map (f.map + g.map)).hom z =
      ((quotientFunctor r m).map f.map).hom z + ((quotientFunctor r m).map g.map).hom z
    rw [Functor.map_add] <;> rfl

/-- **The actual linear coefficient map keeps its original additive quotient representative.**
For `f:S→T`, \(coefficientMap(f)(z)=Q_r^m(f.map)(z)\).

Source: the original actual linear refinement.
-/
theorem coefficientMap_apply {S T : CoefficientObstructionDiagram C A}
    (f : S ⟶ T) (m : ℕ) (z : coefficientObject r S m) :
    (coefficientMap r f m).hom z = ((quotientFunctor r m).map f.map).hom z := rfl

/-- **The original actual coefficient-map identity is identity on quotient classes.**
For original `S`, \(coefficientMap(\mathrm{id})(z)=z\).

Source: the actual module-valued functor identity law.
-/
theorem coefficientMap_id_apply (S : CoefficientObstructionDiagram C A)
    (m : ℕ) (z : coefficientObject r S m) :
    (coefficientMap r (𝟙 S) m).hom z = z := by
  have h := (coefficientFunctor r m).map_id S
  exact congrArg (fun f : coefficientObject r S m ⟶ coefficientObject r S m => f.hom z) h

/-- **Original actual coefficient maps compose in the native linear order.**
For `f:S→T`, `g:T→U`, \(coefficientMap(gf)(z)=coefficientMap(g)(coefficientMap(f)(z))\).

Source: the actual module-valued functor composition law.
-/
theorem coefficientMap_comp_apply {S T U : CoefficientObstructionDiagram C A}
    (f : S ⟶ T) (g : T ⟶ U) (m : ℕ) (z : coefficientObject r S m) :
    (coefficientMap r (f ≫ g) m).hom z =
      (coefficientMap r g m).hom ((coefficientMap r f m).hom z) := by
  have h := (coefficientFunctor r m).map_comp f g
  exact congrArg (fun f : coefficientObject r S m ⟶ coefficientObject r U m => f.hom z) h

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
