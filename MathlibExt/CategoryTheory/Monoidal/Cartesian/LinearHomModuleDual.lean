/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleFunctor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleDual

/-!
# Module-valued internal duals

For a commutative internal ring `R` in a braided Cartesian category, the native internal dual
`dual R M = linearHom M (regular R)` carries the pointwise module `linearHomModule M (regular R)`:
`(φ + ψ)(x) = φ(x) + ψ(x)`, `(-φ)(x) = -φ(x)` and `(c • φ)(x) = c * φ(x)` on generalized points.
For a fixed module only `M.X`, `M.X ⊗ M.X`, `R ⊗ M.X` need to be closed, with the defining
equalizer. With Cartesian closed structure and equalizers, precomposition gives an additive
contravariant functor `(ModuleObjCat R)ᵒᵖ ⥤ ModuleObjCat R`. Its forgetful image is the ambient
`dualFunctor R`, through identity carrier components in both directions.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section FixedModule

variable (R : C) [CommRingObj R] (M : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (lawLhs M (regular R)) (lawRhs M (regular R))]

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M (regular R)` and `lawRhs M (regular R)`, the dual
module is `linearHomModule M (regular R)`. Its carrier is the native `dual R M`, and its operations
are the pointwise classified zero, sum, negative and action. -/
@[reducible]
def dualModule : ModuleObjCat R := linearHomModule M (regular R)

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M (regular R)` and `lawRhs M (regular R)`, the carrier
of the dual module is exactly the native dual object `dual R M`. -/
lemma dualModule_X : (dualModule R M).X = dual R M := rfl

variable {R M}

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M (regular R)` and `lawRhs M (regular R)`, the zero
generalized point of the dual module evaluates to the zero scalar at every vector `x : T ⟶ M.X`. -/
lemma evaluationPoints_dualModule_zero {T : C} (x : T ⟶ M.X) :
    evaluationPoints M (regular R) x (0 : T ⟶ (dualModule R M).X) = 0 :=
  evaluationPoints_linearHomModule_zero M (regular R) x

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M (regular R)` and `lawRhs M (regular R)`, sums of
functionals evaluate as sums of scalars: `(φ + ψ)(x) = φ(x) + ψ(x)` on generalized points. -/
lemma evaluationPoints_dualModule_add {T : C} (φ ψ : T ⟶ (dualModule R M).X) (x : T ⟶ M.X) :
    evaluationPoints M (regular R) x (φ + ψ) =
      evaluationPoints M (regular R) x φ + evaluationPoints M (regular R) x ψ :=
  evaluationPoints_linearHomModule_add M (regular R) φ ψ x

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M (regular R)` and `lawRhs M (regular R)`, the negative
of a functional evaluates as the negative scalar: `(-φ)(x) = -φ(x)`. -/
lemma evaluationPoints_dualModule_neg {T : C} (φ : T ⟶ (dualModule R M).X) (x : T ⟶ M.X) :
    evaluationPoints M (regular R) x (-φ) = -evaluationPoints M (regular R) x φ :=
  evaluationPoints_linearHomModule_neg M (regular R) φ x

/-- For a commutative internal ring `R` in a braided Cartesian category, with `M.X`, `M.X ⊗ M.X`,
`R ⊗ M.X` closed and an equalizer of `lawLhs M (regular R)` and `lawRhs M (regular R)`, the action
on functionals is multiplication of values: `(c • φ)(x) = c * φ(x)` for every parameter-dependent
scalar `c : T ⟶ R`. -/
lemma evaluationPoints_dualModule_smul {T : C} (c : T ⟶ R) (φ : T ⟶ (dualModule R M).X)
    (x : T ⟶ M.X) :
    evaluationPoints M (regular R) x (c • φ) =
      c * (show T ⟶ R from evaluationPoints M (regular R) x φ) := by
  exact evaluationPoints_linearHomModule_smul M (regular R) c φ x

end FixedModule

section Functor

variable [MonoidalClosed C] [HasEqualizers C] (R : C) [CommRingObj R]

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers,
module-valued dualization is the additive contravariant functor
`(ModuleObjCat R)ᵒᵖ ⥤ ModuleObjCat R` sending `M` to `dualModule R M.unop` and `f` to the module map
with carrier `precomp f.unop (regular R)`. -/
def dualModuleFunctor : (ModuleObjCat R)ᵒᵖ ⥤ ModuleObjCat R :=
  linearHomModuleFunctor.flip.obj (regular R)

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers,
module-valued dualization sends `M` to `dualModule R M.unop`. -/
@[simp]
lemma dualModuleFunctor_obj (M : (ModuleObjCat R)ᵒᵖ) :
    (dualModuleFunctor R).obj M = dualModule R M.unop := rfl

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
carrier of the dual of `f` is the original equalizer arrow `precomp f.unop (regular R)`. -/
@[simp]
lemma dualModuleFunctor_map_hom {M N : (ModuleObjCat R)ᵒᵖ} (f : M ⟶ N) :
    ((dualModuleFunctor R).map f).hom = precomp f.unop (regular R) := rfl

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers,
module-valued dualization preserves sums of linear maps in the opposite module category. -/
instance dualModuleFunctor_additive : (dualModuleFunctor R).Additive :=
  inferInstanceAs (linearHomModuleFunctor.flip.obj (regular R)).Additive

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers,
forgetting module-valued dualization gives the ambient `dualFunctor R`. Both directions of every
component have identity carrier, and naturality is the original precomposition equation. -/
def dualModuleFunctorForgetIso : dualModuleFunctor R ⋙ forget R ≅ dualFunctor R :=
  linearHomModuleFunctorFlipObjForgetIso (regular R)

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
forward component of the forgetful comparison for module-valued duals is `𝟙 (dual R M.unop)`. -/
@[simp]
lemma dualModuleFunctorForgetIso_hom_app (M : (ModuleObjCat R)ᵒᵖ) :
    (dualModuleFunctorForgetIso R).hom.app M = 𝟙 (dual R M.unop) := rfl

/-- For a commutative internal ring `R` in a braided Cartesian closed category with equalizers, the
inverse component of the forgetful comparison for module-valued duals is `𝟙 (dual R M.unop)`. -/
@[simp]
lemma dualModuleFunctorForgetIso_inv_app (M : (ModuleObjCat R)ᵒᵖ) :
    (dualModuleFunctorForgetIso R).inv.app M = 𝟙 (dual R M.unop) := rfl

end Functor

variable {R : C} [CommRingObj R]

section FixedDualMaps

variable {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (lawLhs M (regular R)) (lawRhs M (regular R))]
  [HasEqualizer (lawLhs N (regular R)) (lawRhs N (regular R))]

/-- For a commutative internal ring `R` in a braided Cartesian category, suppose `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers
for `M,N` exist. An isomorphism `e : M ≅ N` gives `dualModule R N ≅ dualModule R M` with forward
carrier `precomp e.hom (regular R)` and inverse carrier `precomp e.inv (regular R)`. -/
def dualModuleIso (e : M ≅ N) : dualModule R N ≅ dualModule R M :=
  isoOfCarrier (M := dualModule R N) (N := dualModule R M) (dualIso e)
    (linear := (linearHomModulePrecomp e.hom (regular R)).isModuleObjHom)

/-- For a commutative internal ring `R` in a braided Cartesian category, suppose `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers
for `M,N` exist. Forgetting the fixed module-valued dual isomorphism of `e` gives `dualIso e`. -/
lemma forget_mapIso_dualModuleIso (e : M ≅ N) :
    (forget R).mapIso (dualModuleIso e) = dualIso e := rfl

/-- For a commutative internal ring `R` in a braided Cartesian category, suppose `M.X`,
`M.X ⊗ M.X`, `R ⊗ M.X`, `N.X`, `N.X ⊗ N.X`, `R ⊗ N.X` are closed and the defining dual equalizers
for `M,N` exist. For `f : M ⟶ N`, `v : A ⟶ M.X`, `d : A ⟶ dual R N`, evaluation of the fixed
module-valued dual map at `v,d` is evaluation at `v ≫ f.hom,d`. Under the global functor hypotheses,
this is the value equation for `(dualModuleFunctor R).map f.op`. -/
lemma evaluationPoints_dualModuleFunctor_map (f : M ⟶ N) {A : C}
    (v : A ⟶ M.X) (d : A ⟶ dual R N) :
    evaluationPoints M (regular R) v (d ≫ (linearHomModulePrecomp f (regular R)).hom) =
      evaluationPoints N (regular R) (v ≫ f.hom) d :=
  evaluationPoints_precomp f (regular R) v d

end FixedDualMaps

end CategoryTheory.ModuleObjCat
