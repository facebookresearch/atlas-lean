/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.SuperAlgebra.WeilTensorProduct
public import MathlibExt.LinearAlgebra.TensorProduct.Graded.Map
public import Mathlib.CategoryTheory.ConcreteCategory.Basic

/-!
# Morphisms of super-Weil algebras

* `SuperWeilAlgebra.Hom W W'`: algebra maps commuting with parity and preserving augmentations,
  between carriers in independent universes, with identities and composition.
* `SuperWeilAlgebra.Hom.tensorMap`: the Koszul tensor product of two morphisms, a morphism of
  tensor products compatible with identities and composition.
* `SuperWeilAlgCat k`: super-Weil algebras over `k` with carriers in one universe, and the
  concrete category they form.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w x y z

namespace SuperWeilAlgebra

variable {k : Type u} [Field k]
variable {A : Type v} [Ring A] [Algebra k A] {B : Type w} [Ring B] [Algebra k B]
variable {C : Type x} [Ring C] [Algebra k C]

/-- A morphism from a super-Weil algebra `W` on `A` to a super-Weil algebra `W'` on `B` over a
field `k`, the carriers lying in independent universes: a `k`-algebra map `f : A →ₐ[k] B` with
`f (W.super.parity x) = W'.super.parity (f x)` and `W'.augmentation (f x) = W.augmentation x` for
every `x`. The chosen orders impose no condition. -/
structure Hom (W : SuperWeilAlgebra k A) (W' : SuperWeilAlgebra k B) extends A →ₐ[k] B where
  /-- The algebra map commutes with parity. -/
  map_parity' : ∀ x, toFun (W.super.parity x) = W'.super.parity (toFun x)
  /-- The algebra map preserves the augmentation. -/
  map_augmentation' : ∀ x, W'.augmentation (toFun x) = W.augmentation x

namespace Hom

variable {W : SuperWeilAlgebra k A} {W' : SuperWeilAlgebra k B} {W'' : SuperWeilAlgebra k C}

/-- A super-Weil morphism is applied through its underlying function. -/
instance : FunLike (W.Hom W') A B where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩, _, _⟩
    rcases g with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _⟩, _, _⟩
    congr

/-- A super-Weil morphism is a `k`-algebra map. -/
instance : AlgHomClass (W.Hom W') k A B where
  map_mul f := f.map_mul'
  map_one f := f.map_one'
  map_add f := f.map_add'
  map_zero f := f.map_zero'
  commutes f := f.commutes'

/-- Two super-Weil morphisms with the same values are equal. -/
@[ext]
theorem ext {f g : W.Hom W'} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The underlying algebra map of a super-Weil morphism has the same underlying function. -/
@[simp]
theorem coe_toAlgHom (f : W.Hom W') : ⇑f.toAlgHom = f :=
  rfl

/-- A super-Weil morphism commutes with parity: `f (W.super.parity x) = W'.super.parity (f x)`. -/
theorem map_parity (f : W.Hom W') (x : A) : f (W.super.parity x) = W'.super.parity (f x) :=
  f.map_parity' x

/-- A super-Weil morphism preserves the augmentation: `W'.augmentation (f x) = W.augmentation x`. -/
@[simp]
theorem map_augmentation (f : W.Hom W') (x : A) : W'.augmentation (f x) = W.augmentation x :=
  f.map_augmentation' x

variable (W) in
/-- The identity morphism of a super-Weil algebra, whose algebra map is the identity. -/
protected def id : W.Hom W where
  toAlgHom := AlgHom.id k A
  map_parity' _ := rfl
  map_augmentation' _ := rfl

/-- The identity morphism sends `x` to `x`. -/
@[simp]
theorem id_apply (x : A) : Hom.id W x = x :=
  rfl

/-- The composite `g.comp f` of super-Weil morphisms `f : W → W'` and `g : W' → W''`, whose
algebra map is `x ↦ g (f x)`. -/
def comp (g : W'.Hom W'') (f : W.Hom W') : W.Hom W'' where
  toAlgHom := g.toAlgHom.comp f.toAlgHom
  map_parity' x := by
    change g (f (W.super.parity x)) = W''.super.parity (g (f x))
    rw [f.map_parity, g.map_parity]
  map_augmentation' x := by
    change W''.augmentation (g (f x)) = W.augmentation x
    rw [g.map_augmentation, f.map_augmentation]

/-- The composite of super-Weil morphisms sends `x` to `g (f x)`. -/
@[simp]
theorem comp_apply (g : W'.Hom W'') (f : W.Hom W') (x : A) : g.comp f x = g (f x) :=
  rfl

section TensorMap

variable {A' : Type y} [Ring A'] [Algebra k A'] {B' : Type z} [Ring B'] [Algebra k B']
variable {V : SuperWeilAlgebra k A'} {V' : SuperWeilAlgebra k B'}
variable [GradedAlgebra W.super.parity.parityPiece] [GradedAlgebra W'.super.parity.parityPiece]
variable [GradedAlgebra V.super.parity.parityPiece] [GradedAlgebra V'.super.parity.parityPiece]

/-- The Koszul tensor product of super-Weil morphisms `f : W → W'` and `g : V → V'`, whose
carriers lie in independent universes, for the supplied parity eigenspace gradings of the four
algebras: the morphism `W.tensorProduct V → W'.tensorProduct V'` whose algebra map is
`GradedTensorProduct.map` of `f` and `g` regarded as graded algebra maps, sending `a ⊗ b` to
`f a ⊗ g b`. -/
def tensorMap (f : W.Hom W') (g : V.Hom V') : (W.tensorProduct V).Hom (W'.tensorProduct V') where
  toAlgHom := GradedTensorProduct.map
    (AlgHom.toParityGradedHom _ _ f.toAlgHom f.map_parity)
    (AlgHom.toParityGradedHom _ _ g.toAlgHom g.map_parity)
  map_parity' t := by
    change GradedTensorProduct.map _ _ ((W.tensorProduct V).super.parity t) =
      (W'.tensorProduct V').super.parity (GradedTensorProduct.map _ _ t)
    obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k _ _).surjective t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
        change GradedTensorProduct.map _ _ ((W.tensorProduct V).super.parity (a ᵍ⊗ₜ[k] b)) =
          (W'.tensorProduct V').super.parity (GradedTensorProduct.map _ _ (a ᵍ⊗ₜ[k] b))
        rw [tensorProduct_parity_tmul, GradedTensorProduct.map_tmul,
          GradedTensorProduct.map_tmul, tensorProduct_parity_tmul]
        exact congrArg₂ (fun c d ↦ c ᵍ⊗ₜ[k] d) (f.map_parity a) (g.map_parity b)
    | add s t hs ht => simp only [map_add, hs, ht]
  map_augmentation' t := by
    change (W'.tensorProduct V').augmentation (GradedTensorProduct.map _ _ t) =
      (W.tensorProduct V).augmentation t
    obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k _ _).surjective t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
        change (W'.tensorProduct V').augmentation (GradedTensorProduct.map _ _ (a ᵍ⊗ₜ[k] b)) =
          (W.tensorProduct V).augmentation (a ᵍ⊗ₜ[k] b)
        rw [GradedTensorProduct.map_tmul, tensorProduct_augmentation_tmul,
          tensorProduct_augmentation_tmul]
        exact congrArg₂ (· * ·) (f.map_augmentation a) (g.map_augmentation b)
    | add s t hs ht => simp only [map_add, hs, ht]

/-- The Koszul tensor product of super-Weil morphisms sends `a ⊗ b` to `f a ⊗ g b`. -/
@[simp]
theorem tensorMap_tmul (f : W.Hom W') (g : V.Hom V') (a : A) (b : A') :
    tensorMap f g (a ᵍ⊗ₜ[k] b) = f a ᵍ⊗ₜ[k] g b :=
  GradedTensorProduct.map_tmul _ _ a b

variable (W V) in
/-- The Koszul tensor product of identity morphisms is the identity morphism. -/
@[simp]
theorem tensorMap_id : tensorMap (Hom.id W) (Hom.id V) = Hom.id (W.tensorProduct V) := by
  ext t
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k _ _).surjective t
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact tensorMap_tmul _ _ a b
  | add s t hs ht => simp only [map_add, hs, ht]

end TensorMap

end Hom

section TensorMapComp

variable {A' : Type y} [Ring A'] [Algebra k A'] {B' : Type z} [Ring B'] [Algebra k B']
variable {C' : Type*} [Ring C'] [Algebra k C']
variable {W : SuperWeilAlgebra k A} {W' : SuperWeilAlgebra k B} {W'' : SuperWeilAlgebra k C}
variable {V : SuperWeilAlgebra k A'} {V' : SuperWeilAlgebra k B'} {V'' : SuperWeilAlgebra k C'}
variable [GradedAlgebra W.super.parity.parityPiece] [GradedAlgebra W'.super.parity.parityPiece]
variable [GradedAlgebra W''.super.parity.parityPiece]
variable [GradedAlgebra V.super.parity.parityPiece] [GradedAlgebra V'.super.parity.parityPiece]
variable [GradedAlgebra V''.super.parity.parityPiece]

/-- The Koszul tensor product of super-Weil morphisms preserves composition, for carriers in six
independent universes: `(f'.comp f).tensorMap (g'.comp g) = (f'.tensorMap g').comp
(f.tensorMap g)`. -/
theorem Hom.tensorMap_comp (f' : W'.Hom W'') (f : W.Hom W') (g' : V'.Hom V'') (g : V.Hom V') :
    (f'.comp f).tensorMap (g'.comp g) = (f'.tensorMap g').comp (f.tensorMap g) := by
  ext t
  obtain ⟨t, rfl⟩ := (GradedTensorProduct.of k _ _).surjective t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
      change (f'.comp f).tensorMap (g'.comp g) (a ᵍ⊗ₜ[k] b) =
        f'.tensorMap g' (f.tensorMap g (a ᵍ⊗ₜ[k] b))
      rw [Hom.tensorMap_tmul, Hom.tensorMap_tmul, Hom.tensorMap_tmul]
      rfl
  | add s t hs ht => simp only [map_add, hs, ht]

end TensorMapComp

end SuperWeilAlgebra

/-- Super-Weil algebras over a field `k` with carriers in one universe: a carrier type with its
ring and `k`-algebra structures, and super-Weil data on that carrier. -/
structure SuperWeilAlgCat.{v₁, u₁} (k : Type u₁) [Field k] where
  /-- The underlying type. -/
  carrier : Type v₁
  [isRing : Ring carrier]
  [isAlgebra : Algebra k carrier]
  /-- The super-Weil data on the carrier. -/
  weil : SuperWeilAlgebra k carrier

attribute [instance] SuperWeilAlgCat.isRing SuperWeilAlgCat.isAlgebra

namespace SuperWeilAlgCat

open CategoryTheory

variable {k : Type u} [Field k]

/-- A bundled super-Weil algebra is regarded as its carrier type. -/
instance : CoeSort (SuperWeilAlgCat.{v} k) (Type v) := ⟨carrier⟩

/-- The bundled super-Weil algebra with carrier `A` and super-Weil data `W`. -/
abbrev of {A : Type v} [Ring A] [Algebra k A] (W : SuperWeilAlgebra k A) :
    SuperWeilAlgCat.{v} k :=
  ⟨A, W⟩

/-- The category of super-Weil algebras over `k` with carriers in `Type v`: the morphisms
`X ⟶ Y` are the super-Weil morphisms `X.weil.Hom Y.weil`, the identity is `Hom.id`, and
`f ≫ g = g.comp f`. -/
instance : Category (SuperWeilAlgCat.{v} k) where
  Hom X Y := X.weil.Hom Y.weil
  id X := SuperWeilAlgebra.Hom.id X.weil
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `SuperWeilAlgCat k` is a concrete category: a morphism is its super-Weil morphism, so that
evaluation and composition are those of the underlying functions. -/
instance : ConcreteCategory (SuperWeilAlgCat.{v} k) (fun X Y ↦ X.weil.Hom Y.weil) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

end SuperWeilAlgCat
