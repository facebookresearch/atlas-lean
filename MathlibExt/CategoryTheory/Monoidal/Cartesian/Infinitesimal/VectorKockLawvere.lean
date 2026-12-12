/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Prod
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.KockLawvere
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleFunctor
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleRestriction
public import MathlibExt.CategoryTheory.Monoidal.Closed.InternalHomCoordinates

/-!
# The vector Kock–Lawvere axiom

For an internal module `M` over a commutative ring object `R`, the vector Kock–Lawvere axiom
says that the canonical affine map `M ⊗ M ⟶ (ihom D).obj M`, sending `(a, b)` to
`d ↦ a + ι(d) • b`, is an isomorphism. Here `D` is the object of first-order infinitesimals
with coordinate `ι : D ⟶ R`. Equivalently, every family `T ⊗ D ⟶ M` has a unique affine
expansion. The two projections of the inverse give evaluation at `0_D` and the principal part.

The definition assumes only the equalizer defining `D` and a closed structure on `D`, not
scalar Kock–Lawvere. For the regular module on `R` it recovers the scalar axiom. The affine
maps are natural in the coefficient module and under restriction of the infinitesimal variable.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §I.7, the condition preceding Proposition 7.3 and (7.4).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed
open scoped AddMonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

namespace MonoidalClosed

section ConstantScalars

open scoped CategoryTheory.MonoidalClosed.Pointwise

variable (E : C) [Closed E] (R M : C) [RingObj R] [ModuleObj R M]

/-- The module of `M`-valued functions on a closed object `E`, with scalars constant on `E`.
Transport the module along the product-preserving functor `ihom E`, then restrict scalars along
`const E R : R ⟶ (ihom E).obj R`. -/
@[implicit_reducible]
def constantScalarModule : ModuleObj R ((ihom E).obj M) :=
  letI := ihomMonoidal E
  letI : RingObj ((ihom E).obj R) := Functor.ringObjObj (ihom E) R
  letI : ModuleObj ((ihom E).obj R) ((ihom E).obj M) :=
    Functor.moduleObjObj (ihom E) (⟨R⟩ : RingObjCat C) (⟨M⟩ : ModuleObjCat R)
  ModuleObj.scalarRestriction (const E R) ((ihom E).obj M)

variable {E R M}

/-- Under the constant-scalar action, uncurrying a scalar multiple pulls the scalar back from
the parameter object, not from the function's domain. -/
theorem uncurry_constantScalarModule_smul {T : C} (r : T ⟶ R) (f : T ⟶ (ihom E).obj M) :
    letI := constantScalarModule E R M
    uncurry (r • f) = (snd E T ≫ r) • uncurry f := by
  let := ihomMonoidal E
  let := constantScalarModule E R M
  change uncurry (lift r f ≫ (const E R ▷ (ihom E).obj M) ≫
    Functor.LaxMonoidal.μ (ihom E) R M ≫ (ihom E).map (ModObj.smul (M := R) (X := M))) = _
  simp only [← Category.assoc, lift_whiskerRight, uncurry_natural_right,
    uncurry_lift_ihom_μ, uncurry_comp_const, Hom.smul_def]

end ConstantScalars

open scoped CategoryTheory.MonoidalClosed.Pointwise

/-- Restricting functions along `h : E' ⟶ E` is linear for the constant-scalar module structures
on the two function objects. -/
theorem isModuleObjHom_pre_constantScalarModule {E E' R M : C} [Closed E] [Closed E']
    [RingObj R] [ModuleObj R M] (h : E' ⟶ E) :
    letI := constantScalarModule E R M
    letI := constantScalarModule E' R M
    IsModuleObjHom R ((pre h).app M) := by
  let := constantScalarModule E R M
  let := constantScalarModule E' R M
  refine IsModuleObjHom.ofPointLaws R _ (fun f g ↦ uncurry_injective ?_)
    (fun r f ↦ uncurry_injective ?_)
  · simp only [uncurry_pre_app, uncurry_add, AddMonObj.comp_add]
  · simp only [uncurry_pre_app, uncurry_constantScalarModule_smul, ModObj.comp_smul,
      whiskerRight_snd_assoc]

/-- Postcomposition by an internal module map `g : M ⟶ N` is linear for the constant-scalar
module structures on the two function objects. -/
theorem isModuleObjHom_map_constantScalarModule {E R M N : C} [Closed E]
    [RingObj R] [ModuleObj R M] [ModuleObj R N] (g : M ⟶ N) [IsModuleObjHom R g] :
    letI := constantScalarModule E R M
    letI := constantScalarModule E R N
    IsModuleObjHom R ((ihom E).map g) := by
  let := constantScalarModule E R M
  let := constantScalarModule E R N
  refine IsModuleObjHom.ofPointLaws R _ (fun f₁ f₂ ↦ uncurry_injective ?_)
    (fun r f ↦ uncurry_injective ?_)
  · simp only [uncurry_natural_right, uncurry_add, AddMonObj.add_comp]
  · simp only [uncurry_natural_right, uncurry_constantScalarModule_smul, IsModHom.map_smul]

end MonoidalClosed

section Affine

variable {R : C} [RingObj R] (M : C) [ModuleObj R M] {E : C} (ε : E ⟶ R)

/-- An internal module `M` has unique affine expansions along `ε : E ⟶ R` when every family
`F : T ⊗ E ⟶ M` has unique coefficients `a b : T ⟶ M` with
`F(t,e) = a(t) + ε(e) • b(t)` as morphisms. -/
def HasUniqueModuleAffineExpansion : Prop :=
  ∀ (T : C) (F : T ⊗ E ⟶ M), ∃! p : (T ⟶ M) × (T ⟶ M),
    fst T E ≫ p.1 + (snd T E ≫ ε) • (fst T E ≫ p.2) = F

variable [Closed E]

/-- For a coordinate `ε : E ⟶ R` with `E` closed, the module affine map is the transpose of
`(e, (a, b)) ↦ a + ε(e) • b`. -/
def moduleAffineMap : M ⊗ M ⟶ (ihom E).obj M :=
  curry (snd E (M ⊗ M) ≫ fst M M + (fst E (M ⊗ M) ≫ ε) • (snd E (M ⊗ M) ≫ snd M M))

/-- The family of affine paths with generalized coefficients `a` and `b`, as a map from
`E ⊗ T`, takes `(e,t)` to `a(t) + ε(e) • b(t)`. -/
@[simp]
theorem uncurry_lift_comp_moduleAffineMap {T : C} (a b : T ⟶ M) :
    uncurry (lift a b ≫ moduleAffineMap M ε) = snd E T ≫ a + (fst E T ≫ ε) • (snd E T ≫ b) := by
  rw [moduleAffineMap, uncurry_natural_left, uncurry_curry, AddMonObj.comp_add, ModObj.comp_smul]
  simp

/-- Evaluating the affine family with coefficients `a,b` at an arbitrary generalized element
`e` gives `a + (e ≫ ε) • b`. -/
theorem lift_comp_uncurry_moduleAffineMap {T : C} (a b : T ⟶ M) (e : T ⟶ E) :
    lift e (𝟙 T) ≫ uncurry (lift a b ≫ moduleAffineMap M ε) = a + (e ≫ ε) • b := by
  simp only [uncurry_lift_comp_moduleAffineMap, AddMonObj.comp_add, ModObj.comp_smul,
    lift_fst_assoc, lift_snd_assoc, Category.id_comp]

/-- The affine map is invertible exactly when it classifies all affine expansions, including
families with an arbitrary parameter object. -/
theorem isIso_moduleAffineMap_iff :
    IsIso (moduleAffineMap M ε) ↔ HasUniqueModuleAffineExpansion M ε := by
  rw [isIso_iff_yoneda_map_bijective]
  refine forall_congr' fun T ↦ ?_
  let e : (T ⟶ (ihom E).obj M) ≃ (T ⊗ E ⟶ M) :=
    ((ihom.adjunction E).homEquiv T M).symm.trans
      { toFun F := (β_ T E).hom ≫ F
        invFun F := (β_ T E).inv ≫ F
        left_inv F := by simp
        right_inv F := by simp }
  have h : (e ∘ fun x : T ⟶ M ⊗ M ↦ x ≫ moduleAffineMap M ε) ∘ liftEquiv =
      fun p ↦ fst T E ≫ p.1 + (snd T E ≫ ε) • (fst T E ≫ p.2) := by
    funext p
    change (β_ T E).hom ≫ uncurry (lift p.1 p.2 ≫ moduleAffineMap M ε) = _
    rw [uncurry_lift_comp_moduleAffineMap, AddMonObj.comp_add, ModObj.comp_smul,
      braiding_hom_snd_assoc, braiding_hom_fst_assoc, braiding_hom_snd_assoc]
  rw [← Equiv.comp_bijective _ e, ← Equiv.bijective_comp liftEquiv, h,
    Function.bijective_iff_existsUnique]

/-- Restricting the affine family along `h : E' ⟶ E` replaces its coordinate `ε` by `h ≫ ε`. -/
@[reassoc]
theorem moduleAffineMap_comp_pre {E' : C} [Closed E'] (h : E' ⟶ E) :
    moduleAffineMap M ε ≫ (pre h).app M = moduleAffineMap M (h ≫ ε) := by
  apply uncurry_injective
  rw [uncurry_pre_app, moduleAffineMap, moduleAffineMap, uncurry_curry, uncurry_curry,
    AddMonObj.comp_add, ModObj.comp_smul, whiskerRight_snd_assoc, whiskerRight_fst_assoc,
    whiskerRight_snd_assoc]

/-- If both affine comparisons are invertible, restriction along `h` preserves the inverse's
pair of coefficients for the pulled-back coordinate `h ≫ ε`. -/
@[reassoc]
theorem moduleAffineMap_inv_natural_pre {E' : C} [Closed E'] (h : E' ⟶ E)
    [IsIso (moduleAffineMap M ε)] [IsIso (moduleAffineMap M (h ≫ ε))] :
    (pre h).app M ≫ inv (moduleAffineMap M (h ≫ ε)) = inv (moduleAffineMap M ε) := by
  apply (cancel_epi (moduleAffineMap M ε)).1
  rw [moduleAffineMap_comp_pre_assoc, IsIso.hom_inv_id, IsIso.hom_inv_id]

variable {M} in
/-- Postcomposition by an internal linear map applies it to both affine coefficients. -/
@[reassoc]
theorem moduleAffineMap_natural {N : C} [ModuleObj R N] (g : M ⟶ N) [IsModuleObjHom R g] :
    moduleAffineMap M ε ≫ (ihom E).map g = (g ⊗ₘ g) ≫ moduleAffineMap N ε := by
  apply uncurry_injective
  rw [uncurry_natural_right, moduleAffineMap, uncurry_curry, AddMonObj.add_comp,
    IsModHom.map_smul, ← lift_fst_comp_snd_comp, uncurry_lift_comp_moduleAffineMap]
  simp only [Category.assoc]

/-- For an `S`-module restricted along an internal ring map `f : R ⟶ S`, the affine map for
`ε : E ⟶ R` is the original module's affine map for `ε ≫ f`. -/
theorem moduleAffineMap_restrictScalars {S N : C} [RingObj S] [ModuleObj S N]
    (f : R ⟶ S) [IsRingHom f] :
    letI := ModuleObj.scalarRestriction f N
    moduleAffineMap N ε = moduleAffineMap N (ε ≫ f) := by
  let := ModuleObj.scalarRestriction f N
  simp only [moduleAffineMap, Mod.scalarRestriction_point_smul, Category.assoc]

end Affine

section Canonical

variable (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] (M : C) [ModuleObj R M]

local notation "D" => firstOrderInfinitesimals R
local notation "ιD" => firstOrderInfinitesimals.ι R
local notation "αᵥ" => moduleAffineMap M ιD

/-- The vector Kock–Lawvere axiom for an internal module `M` is invertibility of its affine
comparison `(a, b) ↦ (d ↦ a + ι(d) • b)` for the canonical first-order infinitesimals. -/
class VectorKockLawvere : Prop where
  isIso_moduleAffineMap : IsIso αᵥ

attribute [instance] VectorKockLawvere.isIso_moduleAffineMap

/-- Vector Kock–Lawvere is equivalent to existence and uniqueness of the affine coefficients
of every family of module-valued functions on the disk, with arbitrary parameters. -/
theorem vectorKockLawvere_iff :
    VectorKockLawvere R M ↔ HasUniqueModuleAffineExpansion M ιD :=
  ⟨fun h ↦ (isIso_moduleAffineMap_iff M ιD).1 h.isIso_moduleAffineMap,
    fun h ↦ ⟨(isIso_moduleAffineMap_iff M ιD).2 h⟩⟩

/-- Evaluating the canonical module affine comparison at `0_D` gives the first projection
`fst M M : M ⊗ M ⟶ M`. -/
@[reassoc (attr := simp)]
theorem moduleAffineMap_comp_evalAt_zero :
    αᵥ ≫ evalAt (firstOrderInfinitesimals.zero R) M = fst M M := by
  rw [comp_evalAt]
  simpa only [lift_fst_snd, Category.id_comp, firstOrderInfinitesimals.toUnit_zero_ι,
    zero_smul, add_zero] using
    lift_comp_uncurry_moduleAffineMap M ιD (fst M M) (snd M M)
      (toUnit (M ⊗ M) ≫ firstOrderInfinitesimals.zero R)

namespace VectorKockLawvere

variable [VectorKockLawvere R M]

/-- For a vector Kock–Lawvere module `M`, the isomorphism `M ⊗ M ≅ M^D` whose forward map
sends `(a, b)` to `d ↦ a + ι(d) • b`. -/
def affineIso : M ⊗ M ≅ (ihom D).obj M := asIso αᵥ

/-- The constant part is the first coordinate of the inverse of the affine comparison. -/
def constantPart : (ihom D).obj M ⟶ M := (affineIso R M).inv ≫ fst M M

/-- The principal part is the second coordinate of the inverse of the affine comparison. -/
def principalPart : (ihom D).obj M ⟶ M := (affineIso R M).inv ≫ snd M M

/-- The inverse of the affine comparison pairs the constant and principal parts. -/
theorem lift_constantPart_principalPart :
    lift (constantPart R M) (principalPart R M) = (affineIso R M).inv :=
  lift_comp_fst_snd _

/-- The constant part of an affine family is its first coefficient. -/
@[reassoc (attr := simp)]
theorem moduleAffineMap_comp_constantPart : αᵥ ≫ constantPart R M = fst M M := by
  simp [constantPart, affineIso]

/-- The principal part of an affine family is its second coefficient. -/
@[reassoc (attr := simp)]
theorem moduleAffineMap_comp_principalPart : αᵥ ≫ principalPart R M = snd M M := by
  simp [principalPart, affineIso]

variable {R M} in
/-- Every family of module-valued functions is recovered by applying the affine comparison to
its constant and principal parts. -/
@[reassoc (attr := simp)]
theorem lift_comp_constantPart_principalPart_comp_moduleAffineMap {T : C}
    (f : T ⟶ (ihom D).obj M) :
    lift (f ≫ constantPart R M) (f ≫ principalPart R M) ≫ αᵥ = f := by
  rw [← comp_lift, lift_constantPart_principalPart]
  simp [affineIso]

variable {R M} in
/-- The function family `f` has the affine value `(d,t) ↦ a(t) + ι(d) • b(t)`, where `a` is
its constant part and `b` is its principal part. -/
theorem uncurry_eq_constantPart_add_principalPart {T : C} (f : T ⟶ (ihom D).obj M) :
    uncurry f = snd D T ≫ (f ≫ constantPart R M) +
      (fst D T ≫ ιD) • (snd D T ≫ (f ≫ principalPart R M)) := by
  rw [← uncurry_lift_comp_moduleAffineMap,
    lift_comp_constantPart_principalPart_comp_moduleAffineMap]

/-- The constant part is evaluation at the zero infinitesimal. -/
theorem constantPart_eq_evalAt : constantPart R M = evalAt (firstOrderInfinitesimals.zero R) M :=
  (cancel_epi αᵥ).1 (by simp)

/-- The linear equivalence on generalized points sends an affine coefficient pair to its path.
Its inverse extracts the constant and principal parts. The module structure on paths uses
scalars held constant on the disk. -/
def affineLinearEquiv (T : C) :
    letI := constantScalarModule D R M
    ((T ⟶ M) × (T ⟶ M)) ≃ₗ[T ⟶ R] (T ⟶ (ihom D).obj M) := by
  letI := constantScalarModule D R M
  refine
    { toFun := fun p ↦ lift p.1 p.2 ≫ αᵥ
      invFun := fun f ↦ (f ≫ constantPart R M, f ≫ principalPart R M)
      left_inv := fun p ↦ Prod.ext (by simp) (by simp)
      right_inv := lift_comp_constantPart_principalPart_comp_moduleAffineMap
      map_add' := ?_
      map_smul' := ?_ }
  · intro p q
    apply uncurry_injective
    change uncurry (lift (p.1 + q.1) (p.2 + q.2) ≫ αᵥ) =
      uncurry ((lift p.1 p.2 ≫ αᵥ) + (lift q.1 q.2 ≫ αᵥ))
    rw [uncurry_add]
    simp only [uncurry_lift_comp_moduleAffineMap, AddMonObj.comp_add, _root_.smul_add]
    ac_rfl
  · intro r p
    apply uncurry_injective
    change uncurry (lift (r • p.1) (r • p.2) ≫ αᵥ) = uncurry (r • (lift p.1 p.2 ≫ αᵥ))
    simp only [uncurry_constantScalarModule_smul, uncurry_lift_comp_moduleAffineMap,
      ModObj.comp_smul, _root_.smul_add, smul_smul]
    rw [mul_comm (fst D T ≫ ιD)]

/-- For a vector Kock–Lawvere module `M`, the `R`-module morphism from `M^D` with scalars
constant on `D` to `M` given by the second projection of the inverse affine comparison:
`f ↦ b` where `f(d) = a + ι(d) • b`. -/
def principalPartHom :
    letI := constantScalarModule D R M
    (⟨(ihom D).obj M⟩ : ModuleObjCat R) ⟶ (⟨M⟩ : ModuleObjCat R) := by
  letI := constantScalarModule D R M
  refine ModuleObjCat.Hom.ofPointLaws (principalPart R M) ?_ ?_
  · intro T f g
    exact congrArg _root_.Prod.snd ((affineLinearEquiv R M T).symm.map_add f g)
  · intro T r f
    exact congrArg _root_.Prod.snd ((affineLinearEquiv R M T).symm.map_smul r f)

/-- The internal linear principal-part map has the second projection of the affine inverse
as its underlying arrow. -/
@[simp]
theorem principalPartHom_hom : (principalPartHom R M).hom = principalPart R M := rfl

variable {R M} in
/-- The inverse comparison commutes with every internal linear map between modules satisfying
vector Kock–Lawvere. -/
@[reassoc]
theorem affineIso_inv_natural {N : C} [ModuleObj R N] [VectorKockLawvere R N]
    (g : M ⟶ N) [IsModuleObjHom R g] :
    (ihom D).map g ≫ (affineIso R N).inv = (affineIso R M).inv ≫ (g ⊗ₘ g) := by
  apply (cancel_epi αᵥ).1
  rw [moduleAffineMap_natural_assoc]
  simp [affineIso]

variable {R M} in
/-- Postcomposing a path by an internal linear map between vector Kock–Lawvere modules sends
its principal part to the image of that part under the same linear map. -/
@[reassoc]
theorem principalPart_natural {N : C} [ModuleObj R N] [VectorKockLawvere R N]
    (g : M ⟶ N) [IsModuleObjHom R g] :
    (ihom D).map g ≫ principalPart R N = principalPart R M ≫ g := by
  rw [principalPart, principalPart, affineIso_inv_natural_assoc, tensorHom_snd, Category.assoc]

end VectorKockLawvere

end Canonical

section Regular

variable {R : C} [RingObj R] {E : C} [Closed E] (ε : E ⟶ R)

/-- On the regular module, the module affine comparison is the scalar affine comparison. -/
theorem moduleAffineMap_regular :
    letI := ModuleObj.regular R
    moduleAffineMap R ε = affineMap ε := rfl

end Regular

section RegularAxiom

variable (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)]

/-- Vector Kock–Lawvere on the regular module is precisely scalar Kock–Lawvere. -/
theorem vectorKockLawvere_regular_iff :
    letI := ModuleObj.regular R
    VectorKockLawvere R R ↔ KockLawvere R := by
  let := ModuleObj.regular R
  exact ⟨fun h ↦ ⟨h.isIso_moduleAffineMap⟩, fun h ↦ ⟨h.isIso_affineMap⟩⟩

end RegularAxiom

end CategoryTheory
