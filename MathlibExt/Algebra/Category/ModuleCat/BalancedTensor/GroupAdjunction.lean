/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.Bifunctor
public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensor.HomCoordinates

/-!
# Additive tensor–Hom currying for right modules

Let `R` be an associative ring, `M` a right `R`-module, `N` a left `R`-module, and `I` an
additive commutative group. The group of additive maps `N → I` carries a right `R`-action by
`(h r)(n) = h(r n)`.

An additive map `M ⊗_R N → I` therefore curries to an `Rᵐᵒᵖ`-linear map `M → Hom_ℤ(N, I)`,
with `m ↦ (n ↦ f([m ⊗ n]))`. Uncurrying gives the inverse, and these maps form an additive
equivalence, natural in the source, coefficient and target. For each fixed left module this
is the tensor–Hom adjunction between right modules and additive groups. The tensor and target
carriers share universe `v`, independently of the ring universe.
-/

@[expose] public section

noncomputable section

open CategoryTheory MulOpposite

namespace ModuleCat.BalancedTensor

universe u v

variable (R : Type u) [Ring R]

/-- Currying an additive balanced tensor map in the right-module variable.

For `f : M ⊗_R N ⟶ I` in additive groups, currying gives an `Rᵐᵒᵖ`-linear map from `M` to
additive maps `N → I`. The right action on this Hom group is precomposition with the left
`R`-action on `N`. -/
def groupCurry (M : ModuleCat.{v} Rᵐᵒᵖ) (N : ModuleCat.{v} R) (I : AddCommGrpCat.{v})
    (f : ((groupBifunctor R).obj M).obj N ⟶ I) :
    letI := ChainComplex.homGroupModule R N I
    M →ₗ[Rᵐᵒᵖ] ((forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I) := by
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  letI := ChainComplex.homGroupModule R N I
  let f₀ : TensorProduct.Balanced ℤ R M N →+ I := f.hom
  refine { toFun := fun m => AddCommGrpCat.ofHom ?_, map_add' := ?_, map_smul' := ?_ }
  · refine
      { toFun := fun n => f₀ (TensorProduct.Balanced.mk ℤ R M N m n)
        map_zero' := ?_
        map_add' := ?_ }
    · rw [map_zero, map_zero]
    · intro n n'
      rw [map_add, f₀.map_add]
  · intro m m'
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change f₀ (TensorProduct.Balanced.mk ℤ R M N (m + m') n) =
      f₀ (TensorProduct.Balanced.mk ℤ R M N m n) +
        f₀ (TensorProduct.Balanced.mk ℤ R M N m' n)
    rw [map_add, LinearMap.add_apply, f₀.map_add]
  · intro t m
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    rw [ChainComplex.homGroupModule_smul_apply]
    change f₀ (TensorProduct.Balanced.mk ℤ R M N (t • m) n) =
      f₀ (TensorProduct.Balanced.mk ℤ R M N m (t.unop • n))
    exact congrArg f₀ (by
      simpa only [op_unop] using! TensorProduct.Balanced.balance ℤ R M N t.unop m n)

/-- Uncurrying a right-linear map to an additive Hom group.

An `Rᵐᵒᵖ`-linear map `g : M → Hom_ℤ(N, I)` descends to an additive map `M ⊗_R N → I` by
evaluation on the two factors. -/
def groupUncurry (M : ModuleCat.{v} Rᵐᵒᵖ) (N : ModuleCat.{v} R) (I : AddCommGrpCat.{v})
    (g : letI := ChainComplex.homGroupModule R N I
      M →ₗ[Rᵐᵒᵖ] ((forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I)) :
    ((groupBifunctor R).obj M).obj N ⟶ I := by
  letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  letI := ChainComplex.homGroupModule R N I
  let p : M →ₗ[ℤ] N →ₗ[ℤ] I :=
    { toFun := fun m =>
        { toFun := fun n => (g m).hom n
          map_add' := (g m).hom.map_add
          map_smul' := by
            intro z n
            let h : N →+ I :=
              { toFun := fun n => (g m).hom n
                map_zero' := (g m).hom.map_zero
                map_add' := (g m).hom.map_add }
            simpa only [h, Int.cast_id, RingHom.id_apply] using! map_intCast_smul h ℤ ℤ z n }
      map_add' := by
        intro m m'
        apply LinearMap.ext
        intro n
        change (g (m + m')).hom n = (g m).hom n + (g m').hom n
        exact (congrArg (fun h : (forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I =>
          h.hom n) (g.map_add m m')).trans (by
            simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply])
      map_smul' := by
        intro z m
        apply LinearMap.ext
        intro n
        change (g (z • m)).hom n = z • (g m).hom n
        have h := congrArg
          (fun h : (forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I => h.hom n)
          (map_intCast_smul g ℤ ℤ z m)
        simpa only [Int.cast_id, RingHom.id_apply, AddCommGrpCat.hom_zsmul,
          AddMonoidHom.zsmul_apply] using h }
  have hp (r : R) (m : M) (n : N) : p (op r • m) n = p m (r • n) := by
    change (g (op r • m)).hom n = (g m).hom (r • n)
    rw [g.map_smul, ChainComplex.homGroupModule_smul_apply, unop_op]
  exact AddCommGrpCat.ofHom (TensorProduct.Balanced.lift p hp).toAddMonoidHom

/-- Right-variable uncurrying on pure balanced classes.

For `m : M` and `n : N`, the uncurried map of `g` satisfies `groupUncurry g [m ⊗ n] = (g
m)(n)`. -/
theorem groupUncurry_mk (M : ModuleCat.{v} Rᵐᵒᵖ) (N : ModuleCat.{v} R)
    (I : AddCommGrpCat.{v})
    (g : letI := ChainComplex.homGroupModule R N I
      M →ₗ[Rᵐᵒᵖ] ((forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I)) (m : M) (n : N) :
    letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
    (groupUncurry R M N I g).hom (TensorProduct.Balanced.mk ℤ R M N m n) =
      (g m).hom n := rfl

/-- Right-variable currying evaluates on pure balanced classes.

For an additive balanced tensor map `f`, evaluation of its curried map at `m` and `n` gives
`f([m ⊗ n])`. -/
theorem groupCurry_mk (M : ModuleCat.{v} Rᵐᵒᵖ) (N : ModuleCat.{v} R)
    (I : AddCommGrpCat.{v}) (f : ((groupBifunctor R).obj M).obj N ⟶ I) (m : M) (n : N) :
    letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
    letI := ChainComplex.homGroupModule R N I
    (groupCurry R M N I f m).hom n =
      f.hom (TensorProduct.Balanced.mk ℤ R M N m n) := rfl

/-- Pure balanced classes determine an additive tensor map.

Two additive maps from `M ⊗_R N` to `I` are equal if they agree on `[m ⊗ n]` for all `m` and
`n`. -/
theorem groupHom_ext (M : ModuleCat.{v} Rᵐᵒᵖ) (N : ModuleCat.{v} R) (I : AddCommGrpCat.{v})
    {f g : ((groupBifunctor R).obj M).obj N ⟶ I}
    (h : letI : Module ℤ N := Module.compHom N (algebraMap ℤ R)
      ∀ (m : M) (n : N),
        f.hom (TensorProduct.Balanced.mk ℤ R M N m n) =
          g.hom (TensorProduct.Balanced.mk ℤ R M N m n)) : f = g := by
  let : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  apply AddCommGrpCat.hom_ext
  exact TensorProduct.Balanced.addHom_ext ℤ R M N
    (f := f.hom) (g := g.hom) h

/-- Additive equivalence for right-variable balanced tensor currying.

Currying and uncurrying give an additive equivalence between additive maps `M ⊗_R N → I` and
`Rᵐᵒᵖ`-linear maps `M → Hom_ℤ(N, I)`, with the Hom action defined by domain precomposition. -/
def groupTensorHomEquiv (M : ModuleCat.{v} Rᵐᵒᵖ) (N : ModuleCat.{v} R)
    (I : AddCommGrpCat.{v}) :
    letI := ChainComplex.homGroupModule R N I
    (((groupBifunctor R).obj M).obj N ⟶ I) ≃+
      (M →ₗ[Rᵐᵒᵖ] ((forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I)) := by
  letI := ChainComplex.homGroupModule R N I
  refine
    { toFun := groupCurry R M N I
      invFun := groupUncurry R M N I
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro f
    apply groupHom_ext R M N I
    intro m n
    rw [groupUncurry_mk, groupCurry_mk]
  · intro g
    let : Module ℤ N := Module.compHom N (algebraMap ℤ R)
    apply LinearMap.ext
    intro m
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    rw [groupCurry_mk, groupUncurry_mk]
  · intro f g
    let : Module ℤ N := Module.compHom N (algebraMap ℤ R)
    apply LinearMap.ext
    intro m
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change (groupCurry R M N I (f + g) m).hom n =
      ((groupCurry R M N I f m) + (groupCurry R M N I g m)).hom n
    rw [groupCurry_mk]
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply, groupCurry_mk]
    let z : ((groupBifunctor R).obj M).obj N :=
      TensorProduct.Balanced.mk ℤ R M N m n
    exact AddMonoidHom.add_apply f.hom g.hom z

/-- Currying is contravariant in the right-module source.

For a ring `R`, right-module map `a : M' ⟶ M`, left module `N` and additive target `I`,
currying after the balanced tensor image of `a` equals precomposition by `a`. The ring and
common carrier universes are independent. -/
theorem groupCurry_naturality_source {M M' : ModuleCat.{v} Rᵐᵒᵖ}
    (N : ModuleCat.{v} R) (I : AddCommGrpCat.{v}) (a : M' ⟶ M)
    (f : ((groupBifunctor R).obj M).obj N ⟶ I) :
    letI := ChainComplex.homGroupModule R N I
    groupCurry R M' N I (((groupBifunctor R).map a).app N ≫ f) =
      (groupCurry R M N I f).comp a.hom := by
  let : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  let := ChainComplex.homGroupModule R N I
  apply LinearMap.ext
  intro m
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  rw [groupCurry_mk]
  change f.hom ((((groupBifunctor R).map a).app N).hom
    (TensorProduct.Balanced.mk ℤ R M' N m n)) =
      (groupCurry R M N I f (a.hom m)).hom n
  rw [groupBifunctor_map_mk, groupCurry_mk]

/-- Currying is contravariant in the left-module coefficient.

For an `R`-linear map `a : N' ⟶ N`, currying after `id_M ⊗ a` equals precomposition by `a`
in the additive Hom group. No action on the target group is required. -/
theorem groupCurry_naturality_coefficient (M : ModuleCat.{v} Rᵐᵒᵖ)
    {N N' : ModuleCat.{v} R} (I : AddCommGrpCat.{v}) (a : N' ⟶ N)
    (f : ((groupBifunctor R).obj M).obj N ⟶ I) :
    letI := ChainComplex.homGroupModule R N I
    letI := ChainComplex.homGroupModule R N' I
    groupCurry R M N' I (((groupBifunctor R).obj M).map a ≫ f) =
      (homGroupPrecomp R a I).comp (groupCurry R M N I f) := by
  let : Module ℤ N := Module.compHom N (algebraMap ℤ R)
  let : Module ℤ N' := Module.compHom N' (algebraMap ℤ R)
  let := ChainComplex.homGroupModule R N I
  let := ChainComplex.homGroupModule R N' I
  apply LinearMap.ext
  intro m
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro n
  rw [groupCurry_mk]
  change f.hom ((((groupBifunctor R).obj M).map a).hom
    (TensorProduct.Balanced.mk ℤ R M N' m n)) =
      (homGroupPrecomp R a I (groupCurry R M N I f m)).hom n
  rw [groupBifunctor_obj_map_mk, homGroupPrecomp_apply, groupCurry_mk]

/-- Additive maps out of a left `R`-module form a right `R`-module.

For a ring `R`, left module `N` and additive group `I`, the object `Hom_ℤ(N, I)` has action
`(h r)(n) = h(r n)`. The target needs no `R`-module structure. -/
def groupHomObj (N : ModuleCat.{v} R) (I : AddCommGrpCat.{v}) : ModuleCat.{v} Rᵐᵒᵖ :=
  letI := ChainComplex.homGroupModule R N I
  ModuleCat.of Rᵐᵒᵖ ((forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I)

/-- Postcomposition is right-linear on the additive Hom module.

For `a : I ⟶ I'` of additive groups, send `h : N → I` to `a ∘ h`. This commutes with the
right `R`-action obtained from the left action on `N`. -/
def groupHomMap (N : ModuleCat.{v} R) {I I' : AddCommGrpCat.{v}} (a : I ⟶ I') :
    groupHomObj R N I ⟶ groupHomObj R N I' := by
  letI := ChainComplex.homGroupModule R N I
  letI := ChainComplex.homGroupModule R N I'
  apply ModuleCat.ofHom
  refine { toFun := fun h => h ≫ a, map_add' := ?_, map_smul' := ?_ }
  · intro h h'
    exact Preadditive.add_comp _ _ _ h h' a
  · intro t h
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change a.hom ((t • h).hom n) = (t • (h ≫ a)).hom n
    rw [ChainComplex.homGroupModule_smul_apply, ChainComplex.homGroupModule_smul_apply]
    rfl

/-- Postcomposition in additive Hom evaluates as composition of functions. -/
@[simp]
theorem groupHomMap_apply (N : ModuleCat.{v} R) {I I' : AddCommGrpCat.{v}}
    (a : I ⟶ I') (h : groupHomObj R N I) (n : N) :
    ((groupHomMap R N a).hom h).hom n = a.hom (h.hom n) := rfl

/-- Additive Hom out of a fixed left module as a right-module-valued functor.

For a ring `R` and left module `N`, the functor from additive groups to right `R`-modules
sends `I` to `Hom_ℤ(N, I)` and target maps to postcomposition. -/
def groupHomFunctor (N : ModuleCat.{v} R) : AddCommGrpCat.{v} ⥤ ModuleCat.{v} Rᵐᵒᵖ where
  obj := groupHomObj R N
  map := groupHomMap R N
  map_id I := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change (𝟙 I : I ⟶ I).hom (h.hom n) = h.hom n
    rfl
  map_comp a b := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change (a ≫ b).hom (h.hom n) = b.hom (a.hom (h.hom n))
    rfl

/-- Additive Hom out of a fixed left module preserves addition of target maps. -/
instance groupHomFunctor_additive (N : ModuleCat.{v} R) : (groupHomFunctor R N).Additive where
  map_add := by
    intro I I' a b
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro n
    change (a + b).hom (h.hom n) = a.hom (h.hom n) + b.hom (h.hom n)
    simp only [AddCommGrpCat.hom_add, AddMonoidHom.add_apply]

/-- Balanced tensor with a fixed left module is left adjoint to additive Hom.

For a ring `R` and left `R`-module `N`, the functor `M ↦ M ⊗_R N` from right `R`-modules to
additive groups is left adjoint to `I ↦ Hom_ℤ(N, I)`, with the right action on Hom given by
precomposition. All carriers share universe `v`, independently of the ring universe. -/
def groupTensorAdjunction (N : ModuleCat.{v} R) :
    (groupBifunctor R).flip.obj N ⊣ groupHomFunctor R N :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M I => by
        letI := ChainComplex.homGroupModule R N I
        exact
          { toFun := fun f => ModuleCat.ofHom (groupCurry R M N I f)
            invFun := fun g => groupUncurry R M N I g.hom
            left_inv := fun f => (groupTensorHomEquiv R M N I).left_inv f
            right_inv := fun g => ModuleCat.hom_ext
              ((groupTensorHomEquiv R M N I).right_inv g.hom) }
      homEquiv_naturality_left_symm := by
        intro M' M I a g
        let : Module ℤ N := Module.compHom N (algebraMap ℤ R)
        let := ChainComplex.homGroupModule R N I
        let g₀ : M →ₗ[Rᵐᵒᵖ] ((forget₂ (ModuleCat R) AddCommGrpCat).obj N ⟶ I) := g.hom
        apply groupHom_ext R M' N I
        intro m n
        let l : TensorProduct.Balanced ℤ R M N →+ I := (groupUncurry R M N I g₀).hom
        have hleft := groupUncurry_mk R M' N I (g₀.comp a.hom) m n
        have hmap := groupBifunctor_map_mk R a N m n
        have hright : l
            ((((groupBifunctor R).map a).app N).hom
              (TensorProduct.Balanced.mk ℤ R M' N m n)) = (g₀ (a.hom m)).hom n :=
          (congrArg l hmap).trans (groupUncurry_mk R M N I g₀ (a.hom m) n)
        exact hleft.trans hright.symm
      homEquiv_naturality_right := by
        intro M I I' f a
        let : Module ℤ N := Module.compHom N (algebraMap ℤ R)
        let := ChainComplex.homGroupModule R N I
        let := ChainComplex.homGroupModule R N I'
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro n
        let a₀ : I →+ I' := a.hom
        have hleft := groupCurry_mk R M N I' (f ≫ a) m n
        have hright := (groupHomMap_apply R N a (groupCurry R M N I f m) n).trans
          (congrArg a₀ (groupCurry_mk R M N I f m n))
        exact hleft.trans hright.symm }

/-- Balanced tensor with a fixed left module is a left adjoint. -/
instance groupTensor_isLeftAdjoint (N : ModuleCat.{v} R) :
    ((groupBifunctor R).flip.obj N).IsLeftAdjoint :=
  ⟨groupHomFunctor R N, ⟨groupTensorAdjunction R N⟩⟩

end ModuleCat.BalancedTensor
