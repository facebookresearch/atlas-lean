/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Additive universal property of Grothendieck group completion

For an additive commutative monoid `M`, an additive map from `M` to an abelian
group extends uniquely to its Grothendieck group. This correspondence is an
additive equivalence and extends a biadditive map in both variables.

An additive monoid map induces a map on group completions, with identity and
composition laws. These maps form the group-completion functor from additive
commutative monoids to abelian groups. The map and lift APIs allow independent
universes for their input and target groups.


Write `Groth(M)=GrothendieckAddGroup M` and `of:M→+Groth(M)` for the
canonical generator map.

## References

C. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open CategoryTheory Algebra

universe u v w

namespace Algebra.GrothendieckAddGroup

/-- **Extension followed by restriction.** For an additive map `f:M→G` to an abelian group, `(lift
f).comp of=f`.
-/
@[simp]
theorem lift_comp_of {M : Type u} {G : Type v} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) :
    (GrothendieckAddGroup.lift f).comp GrothendieckAddGroup.of = f :=
  Equiv.symm_apply_apply (GrothendieckAddGroup.lift (M := M) (G := G)) f

/-- **Extension on a generator.** For `f:M→G` and `x:M`, `lift f (of x)=f x`. -/
theorem lift_of {M : Type u} {G : Type v} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (x : M) :
    GrothendieckAddGroup.lift f (GrothendieckAddGroup.of x) = f x :=
  DFunLike.congr_fun (lift_comp_of f) x

/-- **Extension on a localization generator.** `lift f (AddLocalization.addMonoidOf ⊤ x)=f x`. -/
@[simp]
theorem lift_addMonoidOf {M : Type u} {G : Type v}
    [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) (x : M) :
    GrothendieckAddGroup.lift f ((AddLocalization.addMonoidOf ⊤) x) = f x :=
  lift_of f x

/-- **Additive universal property of group completion.** The equivalence `(M→+G)≃+(Groth(M)→+G)`
sends `f` to `lift f`; its inverse sends `g` to `g.comp of`.
-/
noncomputable def liftAddEquiv {M : Type u} {G : Type v}
    [AddCommMonoid M] [AddCommGroup G] :
    (M →+ G) ≃+ (GrothendieckAddGroup M →+ G) where
  toFun := GrothendieckAddGroup.lift
  invFun g := g.comp GrothendieckAddGroup.of
  left_inv f := lift_comp_of f
  right_inv g := GrothendieckAddGroup.lift.apply_symm_apply g
  map_add' f g := by
    have h : (GrothendieckAddGroup.lift f + GrothendieckAddGroup.lift g).comp
        GrothendieckAddGroup.of = f + g := by
      ext x
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, lift_of]
    calc
      GrothendieckAddGroup.lift (f + g) =
          GrothendieckAddGroup.lift
            ((GrothendieckAddGroup.lift f + GrothendieckAddGroup.lift g).comp
              GrothendieckAddGroup.of) := by rw [h]
      _ = GrothendieckAddGroup.lift f + GrothendieckAddGroup.lift g :=
        GrothendieckAddGroup.lift.apply_symm_apply _

/-- **Value of the universal correspondence.** `liftAddEquiv f=GrothendieckAddGroup.lift f`. -/
@[simp]
theorem liftAddEquiv_apply {M : Type u} {G : Type v}
    [AddCommMonoid M] [AddCommGroup G] (f : M →+ G) :
    liftAddEquiv f = GrothendieckAddGroup.lift f :=
  rfl

/-- **Inverse universal correspondence.** `liftAddEquiv.symm g=g.comp GrothendieckAddGroup.of`. -/
@[simp]
theorem liftAddEquiv_symm_apply {M : Type u} {G : Type v}
    [AddCommMonoid M] [AddCommGroup G] (g : GrothendieckAddGroup M →+ G) :
    liftAddEquiv.symm g = g.comp GrothendieckAddGroup.of :=
  rfl

/-- **Extension of a biadditive map.** For additive commutative monoids `M,N`, an abelian group `G`,
and `f:M→+N→+G`, the map `lift₂ f:Groth(M)→+Groth(N)→+G` satisfies `lift₂ f (of x) (of y)=f x
y`.
-/
noncomputable def lift₂ {M : Type u} {N : Type v} {G : Type w}
    [AddCommMonoid M] [AddCommMonoid N] [AddCommGroup G]
    (f : M →+ N →+ G) :
    GrothendieckAddGroup M →+ GrothendieckAddGroup N →+ G :=
  liftAddEquiv ((liftAddEquiv (M := N) (G := G)).toAddMonoidHom.comp f)

/-- **Biadditive extension on two generators.** `lift₂ f (of x) (of y)=f x y`. -/
@[simp]
theorem lift₂_of_of {M : Type u} {N : Type v} {G : Type w}
    [AddCommMonoid M] [AddCommMonoid N] [AddCommGroup G]
    (f : M →+ N →+ G) (x : M) (y : N) :
    lift₂ f (GrothendieckAddGroup.of x) (GrothendieckAddGroup.of y) = f x y := by
  simp only [lift₂, liftAddEquiv_apply, lift_of, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom]

/-- **Induced map on group completions.** For `f:M→+N`, the additive map `map f:Groth(M)→+Groth(N)`
is the extension of `of.comp f` and satisfies `map f (of x)=of(f x)`.
-/
noncomputable def map {M : Type u} {N : Type v} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) : GrothendieckAddGroup M →+ GrothendieckAddGroup N :=
  GrothendieckAddGroup.lift (GrothendieckAddGroup.of.comp f)

/-- **Induced map on a generator.** `map f (of x)=of(f x)`. -/
theorem map_of {M : Type u} {N : Type v} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (x : M) :
    map f (GrothendieckAddGroup.of x) = GrothendieckAddGroup.of (f x) :=
  lift_of (GrothendieckAddGroup.of.comp f) x

/-- **Induced map on a localization generator.** `map f (AddLocalization.addMonoidOf ⊤
x)=AddLocalization.addMonoidOf ⊤ (f x)`.
-/
@[simp]
theorem map_addMonoidOf {M : Type u} {N : Type v}
    [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N) (x : M) :
    map f ((AddLocalization.addMonoidOf ⊤) x) = (AddLocalization.addMonoidOf ⊤) (f x) :=
  map_of f x

/-- **Extensionality on generators.** Additive maps `f,g:Groth(M)→+G` are equal if `f.comp of=g.comp
of`.
-/
@[ext]
theorem hom_ext {M : Type u} {G : Type v} [AddCommMonoid M] [AddCommGroup G]
    (f g : GrothendieckAddGroup M →+ G)
    (h : f.comp GrothendieckAddGroup.of = g.comp GrothendieckAddGroup.of) : f = g :=
  liftAddEquiv.symm.injective h

/-- **Identity on group completion.** `map(AddMonoidHom.id M)=AddMonoidHom.id(Groth(M))`. -/
theorem map_id {M : Type u} [AddCommMonoid M] :
    map (AddMonoidHom.id M) = AddMonoidHom.id (GrothendieckAddGroup M) := by
  apply hom_ext
  ext x
  simp only [AddMonoidHom.comp_apply, map_of, AddMonoidHom.id_apply]

/-- **Composition on group completion.** For `f:M→+N` and `g:N→+P`, `map(g.comp f)=(map g).comp(map
f)`.
-/
theorem map_comp {M : Type u} {N : Type v} {P : Type w}
    [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    (f : M →+ N) (g : N →+ P) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext
  ext x
  simp only [AddMonoidHom.comp_apply, map_of]

end Algebra.GrothendieckAddGroup

namespace AddCommMonCat

/-- **Group-completion functor.** The functor `AddCommMonCat⥤AddCommGrpCat` sends `M` to `Groth(M)`
and a morphism `f` to the induced map `GrothendieckAddGroup.map f.hom`.
-/
noncomputable def grothendieckAddGroup : AddCommMonCat.{u} ⥤ AddCommGrpCat.{u} where
  obj M := AddCommGrpCat.of (GrothendieckAddGroup M)
  map f := AddCommGrpCat.ofHom (Algebra.GrothendieckAddGroup.map f.hom)
  map_id := by
    intro M
    ext : 1
    exact Algebra.GrothendieckAddGroup.map_id
  map_comp := by
    intro M N P f g
    ext : 1
    exact Algebra.GrothendieckAddGroup.map_comp f.hom g.hom

/-- **Object of the group-completion functor.** The underlying type of `grothendieckAddGroup.obj M`
is `GrothendieckAddGroup M`.
-/
@[simp]
theorem grothendieckAddGroup_obj_coe (M : AddCommMonCat.{u}) :
    (grothendieckAddGroup.obj M : Type u) = GrothendieckAddGroup M :=
  rfl

/-- **Morphism of the group-completion functor.** `(grothendieckAddGroup.map
f).hom=Algebra.GrothendieckAddGroup.map f.hom`.
-/
@[simp]
theorem grothendieckAddGroup_map_hom {M N : AddCommMonCat.{u}} (f : M ⟶ N) :
    (grothendieckAddGroup.map f).hom =
      Algebra.GrothendieckAddGroup.map f.hom :=
  rfl

/-- **Functorial action on a generator.** `grothendieckAddGroup.map f (of x)=of(f.hom x)`. -/
@[simp]
theorem grothendieckAddGroup_map_of {M N : AddCommMonCat.{u}} (f : M ⟶ N) (x : M) :
    (grothendieckAddGroup.map f) (GrothendieckAddGroup.of x) =
      GrothendieckAddGroup.of (f.hom x) :=
  Algebra.GrothendieckAddGroup.map_of f.hom x

end AddCommMonCat
