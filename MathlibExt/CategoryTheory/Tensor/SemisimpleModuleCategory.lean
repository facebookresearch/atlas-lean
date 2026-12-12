/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import MathlibExt.CategoryTheory.Tensor.Fusion

/-! # Finite semisimple module categories over a fusion category -/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.FusionModule

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalLeftAction

universe u v

/-- The product of two left actions applies each object, morphism, associator, and unitor in
its own coordinate. Source: Ostrik, *Module categories, weak Hopf algebras and modular
invariants*, Definition 7(iv), <https://doi.org/10.1007/s00031-003-0515-6>. -/
@[instance_reducible]
def prodLeftAction {C : Type*} [Category* C] [MonoidalCategory C]
    {M N : Type*} [Category* M] [Category* N] [MonoidalLeftAction C M]
    [MonoidalLeftAction C N] : MonoidalLeftAction C (M × N) where
  actionObj c m := (c ⊙ₗ m.1, c ⊙ₗ m.2)
  actionHomLeft f m := (f ⊵ₗ m.1, f ⊵ₗ m.2)
  actionHomRight c _ _ g := (c ⊴ₗ g.1, c ⊴ₗ g.2)
  actionHom f g := (f ⊙ₗₘ g.1, f ⊙ₗₘ g.2)
  actionAssocIso c c' m := Iso.prod (αₗ c c' m.1) (αₗ c c' m.2)
  actionUnitIso m := Iso.prod (λₗ m.1) (λₗ m.2)
  actionHom_def f g := Prod.ext (MonoidalLeftAction.actionHom_def f g.1)
    (MonoidalLeftAction.actionHom_def f g.2)
  actionHomRight_id c m := Prod.ext (MonoidalLeftAction.actionHomRight_id c m.1)
    (MonoidalLeftAction.actionHomRight_id c m.2)
  id_actionHomLeft c m := Prod.ext (MonoidalLeftAction.id_actionHomLeft c m.1)
    (MonoidalLeftAction.id_actionHomLeft c m.2)
  actionHom_comp f₁ f₂ g₁ g₂ := Prod.ext (MonoidalLeftAction.actionHom_comp f₁ f₂ g₁.1 g₂.1)
    (MonoidalLeftAction.actionHom_comp f₁ f₂ g₁.2 g₂.2)
  actionAssocIso_hom_naturality f g h :=
    Prod.ext (MonoidalLeftAction.actionAssocIso_hom_naturality f g h.1)
      (MonoidalLeftAction.actionAssocIso_hom_naturality f g h.2)
  actionUnitIso_hom_naturality f :=
    Prod.ext (MonoidalLeftAction.actionUnitIso_hom_naturality f.1)
      (MonoidalLeftAction.actionUnitIso_hom_naturality f.2)
  whiskerLeft_actionHomLeft c _ _ f m :=
    Prod.ext (MonoidalLeftAction.whiskerLeft_actionHomLeft c f m.1)
      (MonoidalLeftAction.whiskerLeft_actionHomLeft c f m.2)
  whiskerRight_actionHomLeft c f m :=
    Prod.ext (MonoidalLeftAction.whiskerRight_actionHomLeft c f m.1)
      (MonoidalLeftAction.whiskerRight_actionHomLeft c f m.2)
  associator_actionHom c₁ c₂ c₃ m :=
    Prod.ext (MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ m.1)
      (MonoidalLeftAction.associator_actionHom c₁ c₂ c₃ m.2)
  leftUnitor_actionHom c m := Prod.ext (MonoidalLeftAction.leftUnitor_actionHom c m.1)
    (MonoidalLeftAction.leftUnitor_actionHom c m.2)
  rightUnitor_actionHom c m := Prod.ext (MonoidalLeftAction.rightUnitor_actionHom c m.1)
    (MonoidalLeftAction.rightUnitor_actionHom c m.2)

/-- The coordinatewise additive structure on the product of two preadditive categories.
See Ostrik, Definition 7(iv), <https://doi.org/10.1007/s00031-003-0515-6>. -/
@[instance_reducible]
def prodPreadditive (M N : Type*) [Category* M] [Category* N] [Preadditive M] [Preadditive N] :
    Preadditive (M × N) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ f g h := Prod.ext (Preadditive.add_comp _ _ _ f.1 g.1 h.1)
    (Preadditive.add_comp _ _ _ f.2 g.2 h.2)
  comp_add _ _ _ f g h := Prod.ext (Preadditive.comp_add _ _ _ f.1 g.1 h.1)
    (Preadditive.comp_add _ _ _ f.2 g.2 h.2)

attribute [local instance] prodPreadditive

/-- The scalar action on morphisms in the product is coordinatewise, with the coordinatewise
additive structure. -/
@[instance_reducible]
def prodLinear (F : Type*) [Semiring F] (M N : Type*) [Category* M] [Category* N]
    [Preadditive M] [Preadditive N] [Linear F M] [Linear F N] : Linear F (M × N) where
  homModule X Y := inferInstanceAs (Module F ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  smul_comp _ _ _ r f g := Prod.ext (Linear.smul_comp _ _ _ r f.1 g.1)
    (Linear.smul_comp _ _ _ r f.2 g.2)
  comp_smul _ _ _ f r g := Prod.ext (Linear.comp_smul _ _ _ f.1 r g.1)
    (Linear.comp_smul _ _ _ f.2 r g.2)

/-- An additive scalar-linear functor `G` together with a coherent invertible lineator for
the given actions. The module structure map `G (c ⊙ₗ m) ≅ c ⊙ₗ G m` is the inverse of
`Functor.LeftLinear.μₗIso`. See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*,
Definition 7.2.1, <https://doi.org/10.1090/surv/205>, for the lineator and its coherence. -/
structure ModuleFunctor (F : Type*) [Semiring F] (C : Type*) [Category* C] [MonoidalCategory C]
    {M N : Type*} [Category* M] [Category* N] [Preadditive M] [Preadditive N]
    [Linear F M] [Linear F N] [MonoidalLeftAction C M] [MonoidalLeftAction C N] (G : M ⥤ N) where
  /-- `G` preserves addition of morphisms. -/
  additive : G.Additive
  /-- `G` preserves scalar multiplication of morphisms. -/
  linear : G.Linear F
  /-- `G` has natural action isomorphisms compatible with the module associativity and unit. -/
  leftLinear : G.LeftLinear C

/-- A finite semisimple left module category over a fusion category is a linear abelian
category with a `MonoidalLeftAction`, semisimplicity, finitely many simple isomorphism classes,
finite-dimensional Hom spaces, and a bilinear action. The action's associativity and unit
isomorphisms satisfy the module pentagon and triangle; bilinearity says the partial functors
in both variables are additive and scalar-linear. The acting and acted-on categories may
have independent object and morphism universes.

Sources: Ostrik, §2.2–2.3, Definition 6, <https://doi.org/10.1007/s00031-003-0515-6>;
Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, Definitions 7.1.2 and 7.3.1,
<https://doi.org/10.1090/surv/205>, for the action, its coherence, and bilinearity. -/
def IsFiniteSemisimple (F : Type*) [Field F] (C : Type*) [Category* C] [Fusion F C]
    (M : Type*) [Category* M] [Abelian M] [Linear F M] [MonoidalLeftAction C M] : Prop :=
  SemisimpleCategory M ∧
    (∃ (n : ℕ) (S : Fin n → M), (∀ i, Simple (S i)) ∧
      ∀ T : M, Simple T → ∃! i, Nonempty (T ≅ S i)) ∧
    (∀ X Y : M, FiniteDimensional F (X ⟶ Y)) ∧
    (∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive ∧
      (MonoidalLeftAction.actionLeft M c).Linear F) ∧
    (∀ m : M, (MonoidalLeftAction.actionRight C m).Additive ∧
      (MonoidalLeftAction.actionRight C m).Linear F)

attribute [local instance] prodLinear prodLeftAction

/-- In the finite semisimple setting, indecomposability means having a nonzero object and
having no equivalence to a coordinatewise product of two nonzero finite semisimple module
categories whose forward functor is an additive scalar-linear module functor. The factors
lie in the object and morphism universes of `M`.

Sources: Ostrik, Definition 7, <https://doi.org/10.1007/s00031-003-0515-6>, and
Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §7.2–7.3,
<https://doi.org/10.1090/surv/205>, for module equivalences and direct sums. -/
def IsIndecomposable (F : Type*) [Field F] (C : Type*) [Category* C] [Fusion F C]
    (M : Type u) [Category.{v} M] [Preadditive M] [Linear F M] [MonoidalLeftAction C M] : Prop :=
  (∃ m : M, ¬ IsZero m) ∧
    ¬ ∃ (M₁ M₂ : Type u) (_ : Category.{v} M₁) (_ : Category.{v} M₂)
        (_ : Abelian M₁) (_ : Abelian M₂) (_ : Linear F M₁) (_ : Linear F M₂)
        (_ : MonoidalLeftAction C M₁) (_ : MonoidalLeftAction C M₂),
        IsFiniteSemisimple F C M₁ ∧ IsFiniteSemisimple F C M₂ ∧
        (∃ m₁ : M₁, ¬ IsZero m₁) ∧ (∃ m₂ : M₂, ¬ IsZero m₂) ∧
        ∃ E : M ≌ M₁ × M₂, Nonempty (ModuleFunctor F C E.functor)

/-- **Finite semisimplicity of the regular module category.** The tensor self-action of a
fusion category is a finite semisimple module category. The self-action is Ostrik's §2.3,
example (i), <https://doi.org/10.1007/s00031-003-0515-6>; the finite semisimplicity assertion is
derived here from the fusion-category axioms. -/
theorem isFiniteSemisimple_self (F : Type*) [Field F] (C : Type*) [Category* C] [Fusion F C] :
    IsFiniteSemisimple F C C := by
  refine ⟨inferInstance, Fusion.finite_simples (k := F), Fusion.hom_finite (k := F),
    fun c => ⟨⟨fun {_ _ f g} => ?_⟩, ⟨fun {_ _} f r => ?_⟩⟩,
    fun m => ⟨⟨fun {_ _ f g} => ?_⟩, ⟨fun {_ _} f r => ?_⟩⟩⟩
  · exact MonoidalPreadditive.whiskerLeft_add f g
  · exact MonoidalLinear.whiskerLeft_smul c r f
  · exact MonoidalPreadditive.add_whiskerRight f g
  · exact MonoidalLinear.smul_whiskerRight r f m

end MetaMathlibExt.FusionModule
