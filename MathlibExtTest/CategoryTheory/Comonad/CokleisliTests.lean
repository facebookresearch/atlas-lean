/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Comonad.CokleisliDoctrine
import MathlibExt.CategoryTheory.Comonad.CokleisliEilenbergMoore
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.Int.Defs

/-!
# Co-Kleisli transport, cofree coalgebras and co-Kleisli semantics

Tests cover the transport formulas for arbitrary comonad opmorphisms, the inverse comparison
of a strong base change, and the full and faithful embedding of co-Kleisli arrows as maps of
cofree coalgebras. For the environment comonad `Bool × -`, flipping the environment is used both
as an opmorphism and as an invertible coalgebra comparison: it changes the value of the
co-Kleisli arrow reading the environment, and both components of the cofree comparison are
evaluated. Forgetting the environment value is a non-invertible opmorphism, and the empty
coalgebra has an invertible counit component although the comultiplication is not invertible.
Co-Kleisli semantics is checked on objects, arrows, modifications and its constraints, and an
adjunction of identity functors with opposite shifts distinguishes the unit and counit of a
lifted bicategorical adjunction.
-/

open CategoryTheory

noncomputable section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CokleisliTests.Generic

open Comonad

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {G : Comonad C} {H : Comonad D} {K : Comonad E} {F : C ⥤ D} {Q : D ⥤ E}

example (M : CokleisliBaseChange G H F) {X Y : Cokleisli G} (f : X ⟶ Y) :
    (M.functor.map f).of = M.comparison.app X.of ≫ F.map f.of :=
  CokleisliBaseChange.functor_map_of M f

example (M : CokleisliBaseChange G H F) (X : Cokleisli G) :
    (M.functor.obj X).of = F.obj X.of :=
  CokleisliBaseChange.functor_obj_of M X

example (X : C) : (CokleisliBaseChange.id G).comparison.app X = 𝟙 (G.obj X) := rfl

example (M : CokleisliBaseChange G H F) (N : CokleisliBaseChange H K Q) (X : C) :
    (M.comp N).comparison.app X = N.comparison.app (F.obj X) ≫ Q.map (M.comparison.app X) :=
  rfl

-- The identity and composite comparisons have identity components in both directions.
example (X : Cokleisli G) : ((CokleisliBaseChange.functorIdIso G).hom.app X).of =
    G.ε.app X.of := rfl

example (X : Cokleisli G) : ((CokleisliBaseChange.functorIdIso G).inv.app X).of =
    G.ε.app X.of := rfl

example (M : CokleisliBaseChange G H F) (N : CokleisliBaseChange H K Q) (X : Cokleisli G) :
    ((M.functorCompIso N).hom.app X).of = K.ε.app (Q.obj (F.obj X.of)) := rfl

example (M : CokleisliBaseChange G H F) (N : CokleisliBaseChange H K Q) (X : Cokleisli G) :
    ((M.functorCompIso N).inv.app X).of = K.ε.app (Q.obj (F.obj X.of)) := rfl

-- Transport commutes with the right adjoints by pure identity arrows, and with the left
-- adjoints by the comparison.
example (M : CokleisliBaseChange G H F) (X : C) :
    (M.toCokleisliIso.hom.app X).of = H.ε.app (F.obj X) := rfl

example (M : CokleisliBaseChange G H F) (X : C) :
    (M.toCokleisliIso.inv.app X).of = H.ε.app (F.obj X) := rfl

example (M : CokleisliBaseChange G H F) (X : Cokleisli G) :
    M.fromCokleisliHom.app X = M.comparison.app X.of := rfl

variable {F₁ F₂ F₃ : C ⥤ D}

example {M : CokleisliBaseChange G H F₁} {N : CokleisliBaseChange G H F₂}
    (α : CokleisliBaseChange.TwoCell M N) (X : Cokleisli G) :
    (α.natTrans.app X).of = H.ε.app (F₁.obj X.of) ≫ α.carrier.app X.of :=
  CokleisliBaseChange.TwoCell.natTrans_app_of α X

example {M : CokleisliBaseChange G H F₁} {N : CokleisliBaseChange G H F₂}
    {P : CokleisliBaseChange G H F₃} (α : CokleisliBaseChange.TwoCell M N)
    (β : CokleisliBaseChange.TwoCell N P) :
    (α.comp β).natTrans = α.natTrans ≫ β.natTrans :=
  CokleisliBaseChange.TwoCell.natTrans_comp α β

example (M : CokleisliBaseChange G H F₁) :
    (CokleisliBaseChange.TwoCell.id M).natTrans = 𝟙 M.functor :=
  CokleisliBaseChange.TwoCell.natTrans_id M

example {α β : CokleisliBaseChange.TwoCell (CokleisliBaseChange.id G)
    (CokleisliBaseChange.id G)} (h : α.carrier = β.carrier) : α = β :=
  CokleisliBaseChange.TwoCell.ext h

-- A strong base change gives a co-Kleisli comparison with components `inv λ_X`.
example (M : StrongCoEMBaseChange G H F) (X : C) :
    M.toCokleisliBaseChange.comparison.app X = M.comparisonIso.inv.app X :=
  StrongCoEMBaseChange.toCokleisliBaseChange_comparison_app M X

example {M : StrongCoEMBaseChange G H F₁} {N : StrongCoEMBaseChange G H F₂}
    (α : CoEMBaseChange.TwoCell M.toCoEMBaseChange N.toCoEMBaseChange) (X : C) :
    (StrongCoEMBaseChange.toCokleisliTwoCell α).carrier.app X = α.carrier.app X := rfl

example (M : StrongCoEMBaseChange G H F) (X : Cokleisli G) :
    M.fromCokleisliIso.hom.app X = M.comparisonIso.inv.app X.of ∧
      M.fromCokleisliIso.inv.app X = M.comparison.app X.of :=
  ⟨rfl, rfl⟩

-- Cofree coalgebras: carriers, carrier maps, transposes and forgetting.
example (X : Cokleisli G) : ((cokleisliToCofreeCoalgebra G).obj X).A = G.obj X.of :=
  cokleisliToCofreeCoalgebra_obj_A G X

example {X Y : Cokleisli G} (f : X ⟶ Y) :
    ((cokleisliToCofreeCoalgebra G).map f).f = G.δ.app X.of ≫ G.map f.of :=
  cokleisliToCofreeCoalgebra_map_f G f

example {X Y : Cokleisli G} (f : X ⟶ Y) :
    (cokleisliToCofreeCoalgebra G).map f = G.adj.homEquiv (G.cofree.obj X.of) Y.of f.of :=
  cokleisliToCofreeCoalgebra_map_eq_homEquiv G f

example : cokleisliToCofreeCoalgebra G ⋙ G.forget = Cokleisli.Adjunction.fromCokleisli G :=
  cokleisliToCofreeCoalgebra_comp_forget G

-- Fullness and faithfulness recover co-Kleisli arrows from coalgebra maps of cofree objects.
example {X Y : Cokleisli G} (f : X ⟶ Y) :
    (cokleisliToCofreeCoalgebra G).preimage ((cokleisliToCofreeCoalgebra G).map f) = f :=
  (cokleisliToCofreeCoalgebra G).preimage_map f

example {X Y : Cokleisli G} (f g : X ⟶ Y)
    (h : (cokleisliToCofreeCoalgebra G).map f = (cokleisliToCofreeCoalgebra G).map g) : f = g :=
  (cokleisliToCofreeCoalgebra G).map_injective h

-- Both components of the cofree comparison of a strong base change.
example (M : StrongCoEMBaseChange G H F) (X : Cokleisli G) :
    (M.cokleisliToCofreeCoalgebraIso.hom.app X).f = M.comparison.app X.of :=
  StrongCoEMBaseChange.cokleisliToCofreeCoalgebraIso_hom_f M X

example (M : StrongCoEMBaseChange G H F) (X : Cokleisli G) :
    (M.cokleisliToCofreeCoalgebraIso.inv.app X).f = M.comparisonIso.inv.app X.of :=
  StrongCoEMBaseChange.cokleisliToCofreeCoalgebraIso_inv_f M X

example {M : StrongCoEMBaseChange G H F₁} {N : StrongCoEMBaseChange G H F₂}
    (α : CoEMBaseChange.TwoCell M.toCoEMBaseChange N.toCoEMBaseChange) :
    M.cokleisliToCofreeCoalgebraIso.hom ≫ Functor.whiskerRight
        (StrongCoEMBaseChange.toCokleisliTwoCell α).natTrans (cokleisliToCofreeCoalgebra H) =
      (cokleisliToCofreeCoalgebra G).whiskerLeft α.lift ≫ N.cokleisliToCofreeCoalgebraIso.hom :=
  StrongCoEMBaseChange.cokleisliToCofreeCoalgebraIso_naturality α

-- A coalgebra whose counit component is invertible has the inverse as its coaction.
example (A : G.Coalgebra) [IsIso (G.ε.app A.A)] : A.a = inv (G.ε.app A.A) :=
  Coalgebra.coaction_eq_inv_counit G A

-- For a comonad with invertible comultiplication, coalgebras are cofree.
example [IsIso G.δ] (A : G.Coalgebra) : A.a = inv (G.ε.app A.A) :=
  Coalgebra.coaction_eq_inv_counit G A

example [IsIso G.δ] (A : G.Coalgebra) : IsIso (G.ε.app A.A) :=
  Coalgebra.counit_isIso G A

example [IsIso G.δ] : (cokleisliToCofreeCoalgebra G).EssSurj := inferInstance

example [IsIso G.δ] : (cokleisliEquivalenceCoalgebra G).functor = cokleisliToCofreeCoalgebra G :=
  rfl

example : Cokleisli (Comonad.id C) ≌ (Comonad.id C).Coalgebra :=
  have : IsIso (Comonad.id C).δ := inferInstanceAs (IsIso (𝟙 _))
  cokleisliEquivalenceCoalgebra (Comonad.id C)

section

open scoped Bicategory.OplaxTrans.ComonadBicat Oplax.OplaxTrans

-- In an indexed family of comonads, substitution along `f` intertwines co-Kleisli transport
-- with the transport of cofree coalgebras, with the evaluated comparison as carrier component.
example {B : Type} [Bicategory.{0, 0} B]
    (D : CoEMDoctrine.IndexedComonadFamily.{0, 0, 0, v₁, u₁} B) {X Y : B} (f : X ⟶ Y)
    (A : Cokleisli (D.toPseudofunctor.obj X).comonad) :
    ((CoEMDoctrine.OneCell.strongBaseChange
        (D.toPseudofunctor.map f)).cokleisliToCofreeCoalgebraIso.hom.app A).f =
      (CoEMDoctrine.OneCell.baseChange (D.toPseudofunctor.map f)).comparison.app A.of := rfl

end

end CokleisliTests.Generic

namespace CokleisliTests.Environment

open Comonad

private def envFunctor : Type ⥤ Type where
  obj X := Bool × X
  map f := ↾fun p => (p.1, f p.2)

private def env : Comonad Type where
  toFunctor := envFunctor
  ε := { app X := ↾fun p => p.2, naturality _ _ f := by ext x; rfl }
  δ := { app X := ↾fun p => (p.1, p), naturality _ _ f := by ext x; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

-- Flipping the environment is an opmorphism.
private def flipOp : CokleisliBaseChange env env (𝟭 Type) where
  comparison := { app X := ↾fun p => (!p.1, p.2)
                  naturality _ _ f := by ext p; rfl }
  counit_app X := by ext p; rfl
  comultiplication_app X := by ext p; rfl

-- The co-Kleisli arrow reading the environment.
private def readEnv : Cokleisli.mk env ℕ ⟶ Cokleisli.mk env Bool := ⟨↾fun p => p.1⟩

example : (readEnv.of) (true, (3 : ℕ)) = true := rfl

-- Transport along the flip changes the value of the arrow.
example : (flipOp.functor.map readEnv).of (true, (3 : ℕ)) = false := rfl

example : (flipOp.functor.map readEnv).of (false, (3 : ℕ)) = true := rfl

-- Two flips compose to the original environment.
example : ((flipOp.comp flipOp).functor.map readEnv).of (true, (3 : ℕ)) = true := rfl

-- Forgetting the environment value, `(e, x) ↦ (true, x)`, is a non-invertible opmorphism.
private def forceTrueOp : CokleisliBaseChange env env (𝟭 Type) where
  comparison := { app X := ↾fun p => (true, p.2)
                  naturality _ _ f := by ext p; rfl }
  counit_app X := by ext p; rfl
  comultiplication_app X := by ext p; rfl

example : ¬ Function.Injective (forceTrueOp.comparison.app PUnit) := by
  intro h
  have h' := congrArg Prod.fst (h (a₁ := (false, PUnit.unit)) (a₂ := (true, PUnit.unit)) rfl)
  cases h'

-- Along it, the arrow reading the environment always reads `true`.
example : (forceTrueOp.functor.map readEnv).of (false, (3 : ℕ)) = true := rfl

-- The pure identity components of the comparison isomorphisms on the environment comonad.
example : ((CokleisliBaseChange.functorIdIso env).hom.app (Cokleisli.mk env ℕ)).of
    (true, (3 : ℕ)) = (3 : ℕ) := rfl

example : ((flipOp.functorCompIso flipOp).inv.app (Cokleisli.mk env ℕ)).of
    (true, (3 : ℕ)) = (3 : ℕ) := rfl

example : (flipOp.toCokleisliIso.inv.app ℕ).of (true, (3 : ℕ)) = (3 : ℕ) := rfl

-- The cofree coalgebra map of the arrow pairs the environment with the value read.
example : ((cokleisliToCofreeCoalgebra env).map readEnv).f (true, (3 : ℕ)) = (true, true) := rfl

private def flipIso : env.toFunctor ⋙ (𝟭 Type) ≅ (𝟭 Type) ⋙ env.toFunctor :=
  NatIso.ofComponents
    (fun X => { hom := ↾fun p => (!p.1, p.2)
                inv := ↾fun p => (!p.1, p.2)
                hom_inv_id := by
                  ext p
                  change (!!p.1, p.2) = p
                  cases p with | mk b x => cases b <;> rfl
                inv_hom_id := by
                  ext p
                  change (!!p.1, p.2) = p
                  cases p with | mk b x => cases b <;> rfl })
    (by intro X Y f; ext p; rfl)

private def flipChange : CoEMBaseChange env env (𝟭 Type) where
  comparison := flipIso.hom
  counit_app X := by ext p; rfl
  comultiplication_app X := by ext p; rfl

private def strongFlip : StrongCoEMBaseChange env env (𝟭 Type) where
  toCoEMBaseChange := flipChange
  comparison_isIso := by
    change IsIso flipIso.hom
    infer_instance

-- The inverse comparison of the strong flip is again the flip.
example : strongFlip.toCokleisliBaseChange.comparison.app ℕ (false, (3 : ℕ)) =
    (true, (3 : ℕ)) :=
  congrArg (fun f : Bool × ℕ ⟶ Bool × ℕ => f (true, (3 : ℕ)))
    (strongFlip.comparisonIso.hom_inv_id_app ℕ)

-- Both components of the cofree comparison along the strong flip.
example : (strongFlip.cokleisliToCofreeCoalgebraIso.hom.app (Cokleisli.mk env ℕ)).f
    (true, (3 : ℕ)) = (false, (3 : ℕ)) := rfl

example : (strongFlip.cokleisliToCofreeCoalgebraIso.inv.app (Cokleisli.mk env ℕ)).f
    (false, (3 : ℕ)) = (true, (3 : ℕ)) :=
  congrArg (fun φ => φ.f (true, (3 : ℕ)))
    (strongFlip.cokleisliToCofreeCoalgebraIso.hom_inv_id_app (Cokleisli.mk env ℕ))

-- The empty type carries a coalgebra of the environment comonad whose counit component is
-- invertible, although the comultiplication of this comonad is not.
private def emptyCoalgebra : env.Coalgebra where
  A := PEmpty
  a := ↾fun x => x.elim
  counit := by ext x; exact x.elim
  coassoc := by ext x; exact x.elim

private instance : IsIso (env.ε.app emptyCoalgebra.A) :=
  ⟨⟨↾fun x => x.elim, by ext p; exact p.2.elim, by ext x; exact x.elim⟩⟩

example : emptyCoalgebra.a = inv (env.ε.app emptyCoalgebra.A) :=
  Coalgebra.coaction_eq_inv_counit env emptyCoalgebra

example : ¬ IsIso env.δ := by
  intro h
  have h' : IsIso (env.δ.app PUnit) := inferInstance
  have hs := ((isIso_iff_bijective (env.δ.app PUnit)).mp h').2 (true, false, PUnit.unit)
  obtain ⟨⟨e, x⟩, hx⟩ := hs
  have he₁ : e = true := congrArg Prod.fst hx
  have he₂ : e = false := congrArg (fun p => p.2.1) hx
  have : true = false := he₁.symm.trans he₂
  cases this

end CokleisliTests.Environment

namespace CokleisliTests.Semantics

open Comonad Comonad.CokleisliDoctrine
open scoped Bicategory.LaxTrans.ComonadBicat Oplax.LaxTrans

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D]

-- Lax transformations and modifications recover ordinary co-Kleisli data.
example {G : Comonad C} {H : Comonad D} {F : C ⥤ D} (M : CokleisliBaseChange G H F) (A : C) :
    (OneCell.cokleisliBaseChange (OneCell.ofCokleisliBaseChange M)).comparison.app A =
      M.comparison.app A := rfl

example {G : Comonad C} {H : Comonad D} {F Q : C ⥤ D} {M : CokleisliBaseChange G H F}
    {N : CokleisliBaseChange G H Q} (α : CokleisliBaseChange.TwoCell M N) (A : C) :
    (TwoCell.cokleisliTwoCell (TwoCell.ofCokleisliTwoCell α)).carrier.app A =
      α.carrier.app A := rfl

example {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v₁, u₁}} (M : X ⟶ Y)
    {A B : Cokleisli X.toComonadBicat.comonad} (f : A ⟶ B) :
    ((cokleisliSemantics.map M).toFunctor.map f).of =
      (OneCell.cokleisliBaseChange M).comparison.app A.of ≫ (OneCell.carrier M).map f.of := rfl

example {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v₁, u₁}} {M N : X ⟶ Y} (α : M ⟶ N)
    (A : Cokleisli X.toComonadBicat.comonad) :
    ((cokleisliSemantics.map₂ α).toNatTrans.app A).of =
      Y.toComonadBicat.comonad.ε.app ((OneCell.carrier M).obj A.of) ≫
        (TwoCell.carrier α).app A.of := rfl

-- The constraints of co-Kleisli semantics have identity components.
example (X : Bicategory.LaxTrans.ComonadBicat Cat.{v₁, u₁})
    (A : Cokleisli X.toComonadBicat.comonad) :
    (cokleisliSemantics.mapId X).hom.toNatTrans.app A = 𝟙 _ := rfl

example {X Y Z : Bicategory.LaxTrans.ComonadBicat Cat.{v₁, u₁}} (M : X ⟶ Y) (N : Y ⟶ Z)
    (A : Cokleisli X.toComonadBicat.comonad) :
    (cokleisliSemantics.mapComp M N).inv.toNatTrans.app A = 𝟙 _ := rfl

-- The lifted adjunction's unit and counit are the evaluated semantic unit and counit.
example {X Y : Bicategory.LaxTrans.ComonadBicat Cat.{v₁, u₁}} {f : X ⟶ Y} {g : Y ⟶ X}
    (A : Bicategory.Adjunction f g) (B : Cokleisli X.toComonadBicat.comonad) :
    (cokleisliAdjunction A).unit.app B =
      ((cokleisliSemantics.mapId X).inv ≫ cokleisliSemantics.map₂ A.unit ≫
        (cokleisliSemantics.mapComp f g).hom).toNatTrans.app B := rfl

end CokleisliTests.Semantics

namespace CokleisliTests.EnvironmentSemantics

open Comonad Comonad.CokleisliDoctrine
open scoped Bicategory.LaxTrans.ComonadBicat Oplax.LaxTrans

private def envFunctor : Type ⥤ Type where
  obj X := Bool × X
  map f := ↾fun p => (p.1, f p.2)

private def env : Comonad Type where
  toFunctor := envFunctor
  ε := { app X := ↾fun p => p.2, naturality _ _ f := by ext x; rfl }
  δ := { app X := ↾fun p => (p.1, p), naturality _ _ f := by ext x; rfl }
  coassoc X := by ext p; rfl
  left_counit X := by ext p; rfl
  right_counit X := by ext p; rfl

private def flipOp : CokleisliBaseChange env env (𝟭 Type) where
  comparison := { app X := ↾fun p => (!p.1, p.2)
                  naturality _ _ f := by ext p; rfl }
  counit_app X := by ext p; rfl
  comultiplication_app X := by ext p; rfl

private abbrev envObject : Bicategory.LaxTrans.ComonadBicat Cat.{0, 1} :=
  Bicategory.LaxTrans.ComonadBicat.ofComonad Type env

-- These identity functors only change the stated category, so that concrete co-Kleisli arrows
-- of `env` can be evaluated as functions of types.
private def toEnv : Cokleisli envObject.toComonadBicat.comonad ⥤ Cokleisli env := 𝟭 _

private def fromEnv : Cokleisli env ⥤ Cokleisli envObject.toComonadBicat.comonad := 𝟭 _

private def readEnv : Cokleisli.mk env ℕ ⟶ Cokleisli.mk env Bool := ⟨↾fun p => p.1⟩

private def flip : envObject ⟶ envObject := OneCell.ofCokleisliBaseChange flipOp

-- Co-Kleisli semantics of the flip changes the value of the arrow reading the environment.
example : (toEnv.map ((cokleisliSemantics.map flip).toFunctor.map (fromEnv.map readEnv))).of
    (true, (3 : ℕ)) = false := rfl

example : (toEnv.map ((cokleisliSemantics.map (flip ≫ flip)).toFunctor.map
    (fromEnv.map readEnv))).of (true, (3 : ℕ)) = true := rfl

end CokleisliTests.EnvironmentSemantics

-- Multiplication by `ofAdd 1` is a non-involutive automorphism of the identity functor, so the
-- unit and counit of the following adjunction are distinguished.
namespace CokleisliTests.Shift

open Comonad Comonad.CokleisliDoctrine
open scoped Bicategory.LaxTrans.ComonadBicat Oplax.LaxTrans Oplax.LaxTrans.OplaxFunctor

private abbrev C := SingleObj (Multiplicative ℤ)

private def shiftAdjunction : (𝟭 C) ⊣ (𝟭 C) where
  unit :=
    { app _ := Multiplicative.ofAdd 1
      naturality _ _ f := mul_comm (G := Multiplicative ℤ) _ _ }
  counit :=
    { app _ := Multiplicative.ofAdd (-1)
      naturality _ _ f := mul_comm (G := Multiplicative ℤ) _ _ }
  left_triangle_components _ := by rfl
  right_triangle_components _ := by rfl

private abbrev comonadObject : Bicategory.LaxTrans.ComonadBicat Cat.{0, 0} :=
  Bicategory.LaxTrans.ComonadBicat.ofComonad C (Comonad.id C)

private def star : Cokleisli comonadObject.toComonadBicat.comonad :=
  Cokleisli.mk _ (SingleObj.star (Multiplicative ℤ))

private def comonadAdjunction : Bicategory.Adjunction (𝟙 comonadObject) (𝟙 comonadObject) where
  unit.as :=
    { app _ := shiftAdjunction.unit.toCatHom₂
      naturality _ := by apply Cat.Hom₂.ext; ext X; rfl }
  counit.as :=
    { app _ := shiftAdjunction.counit.toCatHom₂
      naturality _ := by apply Cat.Hom₂.ext; ext X; rfl }
  left_triangle := by
    apply Oplax.LaxTrans.homCategory.ext
    intro a
    apply Cat.Hom₂.ext
    ext X
    rfl
  right_triangle := by
    apply Oplax.LaxTrans.homCategory.ext
    intro a
    apply Cat.Hom₂.ext
    ext X
    rfl

example : ((cokleisliAdjunction comonadAdjunction).unit.app star).of =
    Multiplicative.ofAdd (1 : ℤ) := rfl

example : ((cokleisliAdjunction comonadAdjunction).counit.app star).of =
    Multiplicative.ofAdd (-1 : ℤ) := rfl

end CokleisliTests.Shift
