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

public import MathlibExt.RingTheory.DifferentialGraded.TensorPowers
public import Mathlib.CategoryTheory.Monoidal.Comon_
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.HomologicalComplexLimits

/-!
# Tensor coalgebra carrier with deconcatenation

For `V : CochainComplex (ModuleCat R) ℤ`, the tensor coalgebra carrier is the countable
coproduct `T(V) = ∐ₙ V^⊗n` with inclusions, deconcatenation assembled from the
existing `tensorPowObj_add` maps, counit (degree-0 projection), and functorial
map from `tensorPowMap`. A `ComonObj` instance packages
coassociativity and left/right counity, proved from the finite `add`
coherence (`add_zero_left`, `add_assoc`, `add_naturality`) via
`Sigma.hom_ext`/`Sigma.ι_comp_desc` and finite-sum manipulation. The comonoid-map
layer proves counit/deconcatenation preservation for `tensorCoalgebraMap`
from per-split naturality, packages the canonical `IsComonHom` instance, and
bundles the comonoid-valued functor. Essential
inclusion computation laws are exposed as `@[simp]` lemmas. `tensorCoalgebraUnitIso`,
`splitMap`, `deconcatComponent`, and `counitComponent` are public because public
computation lemmas name them; remaining triple/counity proof helpers are private.
Finite-sum distributivity of `tensorHom` is consumed from the generic
`HomologicalComplex.tensorHom_sum`/`sum_tensorHom` laws; this leaf keeps no
local duplicates.

## Declaration inventory (this leaf)

* `tensorCoalgebraCarrier`: countable coproduct `∐ₙ tensorPowObj V n`.
* `tensorCoalgebraIncl`: coproduct inclusions.
* `tensorCoalgebraUnitIso`/`splitMap`/`deconcatComponent`/`counitComponent`:
  public unit iso and deconcat/counit components named by public `simp` lemmas.
* `tensorCoalgebraDeconcat`: `Sigma.desc` of the public deconcatenation
  components (finite `Fin (n+1)` sum via `tensorPowObj_add`).
* `tensorCoalgebraCounit`: degree-0 projection via `Sigma.desc`.
* `tensorCoalgebraMap`/`tensorCoalgebraMap_id`/`tensorCoalgebraMap_comp`:
  functorial map from `tensorPowMap`.
* `splitMap_naturality` (private): per-split naturality under `tensorCoalgebraMap`.
* `tensorCoalgebraMap_counit`/`tensorCoalgebraMap_deconcat`: public comonoid-map
  preservation laws with the honest orientation (no associativity/comonoid
  re-proof).
* `tensorCoalgebraComonObj`: `ComonObj` instance (coassoc + counity).
* `tensorCoalgebraMap_isComonHom`: canonical `IsComonHom` instance for the map.
* `tensorCoalgebraFunctor`: comonoid-valued functor on carriers/maps.
* Computation `simp` lemmas for `incl ≫ Δ`, `incl ≫ ε`, and `incl ≫ map`.

## Nonclaims

* Not cofree: this file supplies the tensor-coalgebra comonoid and
  comonoid-valued functor, but no coextension/restriction universal property or
  conilpotent-cofree claim. Deriving such a property from the
  elementwise `IsConilpotent` predicate requires a finite-stage/finitely-supported
  factorization into the countable coproduct.
* No coderivation, differential compatibility, universal property,
  bijection/adjunction, completion, product total, or derived content.
* No `IsRedComul`/`IsConilpotent` theorem: pointwise exhaustion
  requires a finite-support factorization for elements of a countable
  coproduct in `CochainComplex`, which is not part of this file.
* Global instances: `tensorCoalgebraComonObj` and `tensorCoalgebraMap_isComonHom`
  only; no `down ℤ` API; thin `CochainComplex` specialization.

## Import justification

`TensorPowers` supplies `tensorPowObj`, `tensorPowObj_add` and its coherence,
including the generic `HomologicalComplex.tensorHom_sum`/`sum_tensorHom`
distributivity via `TensorHomFunctoriality`; this leaf consumes those generic
laws directly with no local duplicates.
`Comon_` supplies the `ComonObj`/`IsComonHom`/`Comon` vocabulary without
claiming any predicate.
`ModuleCat.Colimits` and `HomologicalComplexLimits` supply the colimit
instances for the countable coproduct carrier (`Sigma.desc`/`Sigma.ι`).
This leaf constructs the tensor-coalgebra comonoid and comonoid-valued
functor but proves no finite-support factorization or cofree universal
property; it assembles no tensor-over-carrier distribution and consumes no
tensor-preservation instances.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- Tensor coalgebra carrier as a countable coproduct of finite tensor powers. -/
noncomputable def tensorCoalgebraCarrier (V : CochainComplex (ModuleCat R) ℤ) :
    CochainComplex (ModuleCat R) ℤ :=
  ∐ fun n : ℕ => tensorPowObj V n

/-- Coproduct inclusions into the tensor coalgebra carrier. -/
noncomputable def tensorCoalgebraIncl (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ) :
    tensorPowObj V n ⟶ tensorCoalgebraCarrier V :=
  Sigma.ι _ n

/-- Unit identification for degree zero: `tensorPowObj V 0` is the tensor unit. -/
noncomputable def tensorCoalgebraUnitIso (V : CochainComplex (ModuleCat R) ℤ) :
    tensorPowObj V 0 ≅ 𝟙_ (CochainComplex (ModuleCat R) ℤ) :=
  eqToIso (by rfl)

/-- Single split map for `i + j = n`: inverse `add` iso followed by tensor of
inclusions. Each split names `tensorPowObj_add` explicitly (no wrapper). -/
noncomputable def splitMap (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ)
    (k : Fin (n + 1)) :
    tensorPowObj V n ⟶
      HomologicalComplex.tensorObj (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V) :=
  have h : k.val + (n - k.val) = n := Nat.add_sub_cancel' k.is_le
  have hn : n = k.val + (n - k.val) := h.symm
  eqToHom (congrArg (tensorPowObj V) hn) ≫
    (tensorPowObj_add V k.val (n - k.val)).hom ≫
    HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
      (tensorCoalgebraIncl V (n - k.val))

/-- Deconcatenation component on degree `n`: sum over the `n+1` splits. -/
noncomputable def deconcatComponent (V : CochainComplex (ModuleCat R) ℤ)
    (n : ℕ) :
    tensorPowObj V n ⟶
      HomologicalComplex.tensorObj (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V) :=
  ∑ k : Fin (n + 1), splitMap V n k

/-- Deconcatenation on the carrier via the coproduct universal property. -/
noncomputable def tensorCoalgebraDeconcat (V : CochainComplex (ModuleCat R) ℤ) :
    tensorCoalgebraCarrier V ⟶
      HomologicalComplex.tensorObj (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V) :=
  Sigma.desc fun n => deconcatComponent V n

/-- Counit component: unit iso on degree zero, zero elsewhere. -/
noncomputable def counitComponent (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ) :
    tensorPowObj V n ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ) :=
  match n with
  | 0 => (tensorCoalgebraUnitIso V).hom
  | _ + 1 => 0

/-- Counit via the coproduct universal property. -/
noncomputable def tensorCoalgebraCounit (V : CochainComplex (ModuleCat R) ℤ) :
    tensorCoalgebraCarrier V ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ) :=
  Sigma.desc fun n => counitComponent V n

/-- Functorial map on carriers via `tensorPowMap` and the coproduct
universal property. -/
noncomputable def tensorCoalgebraMap {V W : CochainComplex (ModuleCat R) ℤ}
    (f : V ⟶ W) :
    tensorCoalgebraCarrier V ⟶ tensorCoalgebraCarrier W :=
  Sigma.desc fun n => tensorPowMap f n ≫ tensorCoalgebraIncl W n

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Inclusion/deconcatenation computation: `tensorCoalgebraIncl V n` followed by
`tensorCoalgebraDeconcat V` equals `deconcatComponent V n`. -/
@[simp]
theorem tensorCoalgebraIncl_deconcat (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ) :
    tensorCoalgebraIncl V n ≫ tensorCoalgebraDeconcat V = deconcatComponent V n :=
  Sigma.ι_comp_desc _ _

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Zero-length deconcatenation is the unique `(0,0)` split: the
`tensorPowObj_add` map followed by the tensor of degree-zero inclusions.
Rewrite input for the shifted-Bar coaugmentation group-like law. -/
theorem deconcatComponent_zero (V : CochainComplex (ModuleCat R) ℤ) :
    deconcatComponent V 0 =
      (tensorPowObj_add V 0 0).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
          (tensorCoalgebraIncl V 0) := by
  unfold deconcatComponent
  rw [Fin.sum_univ_one]
  have hsplit : splitMap V 0 0 =
      eqToHom (congrArg (tensorPowObj V) (rfl : (0 : ℕ) = 0 + 0)) ≫
        (tensorPowObj_add V 0 0).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
          (tensorCoalgebraIncl V 0) := rfl
  rw [hsplit]
  have h_eq : eqToHom (congrArg (tensorPowObj V) (rfl : (0 : ℕ) = 0 + 0)) = 𝟙 _ :=
    rfl
  rw [h_eq, Category.id_comp]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Inclusion/counit computation: `tensorCoalgebraIncl V n` followed by
`tensorCoalgebraCounit V` equals `counitComponent V n`. -/
@[simp]
theorem tensorCoalgebraIncl_counit (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ) :
    tensorCoalgebraIncl V n ≫ tensorCoalgebraCounit V = counitComponent V n :=
  Sigma.ι_comp_desc _ _

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Inclusion/map computation: `tensorCoalgebraIncl V n` followed by
`tensorCoalgebraMap f` equals `tensorPowMap f n` followed by
`tensorCoalgebraIncl W n`. -/
@[simp]
theorem tensorCoalgebraIncl_map {V W : CochainComplex (ModuleCat R) ℤ}
    (f : V ⟶ W) (n : ℕ) :
    tensorCoalgebraIncl V n ≫ tensorCoalgebraMap f =
      tensorPowMap f n ≫ tensorCoalgebraIncl W n :=
  Sigma.ι_comp_desc _ _

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Functorial identity: `tensorCoalgebraMap (𝟙 V)` equals `𝟙`. -/
theorem tensorCoalgebraMap_id (V : CochainComplex (ModuleCat R) ℤ) :
    tensorCoalgebraMap (𝟙 V) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro n
  change tensorCoalgebraIncl V n ≫ tensorCoalgebraMap (𝟙 V) =
    tensorCoalgebraIncl V n ≫ 𝟙 _
  rw [tensorCoalgebraIncl_map, tensorPowMap_id, Category.id_comp,
    Category.comp_id]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)] [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃] [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃] in
/-- Functorial composition: `tensorCoalgebraMap (f ≫ g)` equals
`tensorCoalgebraMap f ≫ tensorCoalgebraMap g`. -/
theorem tensorCoalgebraMap_comp {V W Z : CochainComplex (ModuleCat R) ℤ}
    (f : V ⟶ W) (g : W ⟶ Z) :
    tensorCoalgebraMap (f ≫ g) = tensorCoalgebraMap f ≫ tensorCoalgebraMap g := by
  apply Sigma.hom_ext
  intro n
  change tensorCoalgebraIncl V n ≫ tensorCoalgebraMap (f ≫ g) =
    tensorCoalgebraIncl V n ≫ (tensorCoalgebraMap f ≫ tensorCoalgebraMap g)
  rw [tensorCoalgebraIncl_map, ← Category.assoc, tensorCoalgebraIncl_map,
    Category.assoc, tensorCoalgebraIncl_map, ← Category.assoc, tensorPowMap_comp]

/-- Naturality of each deconcatenation split under `tensorCoalgebraMap`.
Private helper for the comonoid-map preservation laws. -/
private theorem splitMap_naturality {V W : CochainComplex (ModuleCat R) ℤ}
    (f : V ⟶ W) (n : ℕ) (k : Fin (n + 1)) :
    splitMap V n k ≫
        HomologicalComplex.tensorHom (tensorCoalgebraMap f) (tensorCoalgebraMap f) =
      tensorPowMap f n ≫ splitMap W n k := by
  have hn : n = k.val + (n - k.val) :=
    (Nat.add_sub_cancel' (Nat.le_of_lt_succ k.is_lt)).symm
  have hV : splitMap V n k =
      eqToHom (congrArg (tensorPowObj V) hn) ≫
        (tensorPowObj_add V k.val (n - k.val)).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
          (tensorCoalgebraIncl V (n - k.val)) := rfl
  have hW : splitMap W n k =
      eqToHom (congrArg (tensorPowObj W) hn) ≫
        (tensorPowObj_add W k.val (n - k.val)).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl W k.val)
          (tensorCoalgebraIncl W (n - k.val)) := rfl
  have heq_general : ∀ {m p : ℕ} (e : m = p),
      eqToHom (congrArg (tensorPowObj V) e) ≫ tensorPowMap f p =
      tensorPowMap f m ≫ eqToHom (congrArg (tensorPowObj W) e) := by
    intro m p e
    subst e
    simp
  have hnat := tensorPowObj_add_naturality f k.val (n - k.val)
  have hpre : ((eqToHom (congrArg (tensorPowObj V) hn) ≫
      (tensorPowObj_add V k.val (n - k.val)).hom) ≫
      HomologicalComplex.tensorHom (tensorPowMap f k.val)
        (tensorPowMap f (n - k.val))) =
      ((tensorPowMap f n ≫ eqToHom (congrArg (tensorPowObj W) hn)) ≫
      (tensorPowObj_add W k.val (n - k.val)).hom) := by
    simp only [Category.assoc]
    rw [← hnat]
    simp only [← Category.assoc]
    rw [heq_general hn]
  rw [hV, hW]
  simp only [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
    tensorCoalgebraIncl_map]
  rw [← HomologicalComplex.tensorHom_comp_tensorHom]
  simp only [← Category.assoc]
  rw [hpre]

/-- `tensorCoalgebraMap` preserves deconcatenation. -/
theorem tensorCoalgebraMap_deconcat {V W : CochainComplex (ModuleCat R) ℤ}
    (f : V ⟶ W) :
    tensorCoalgebraMap f ≫ tensorCoalgebraDeconcat W =
      tensorCoalgebraDeconcat V ≫
        HomologicalComplex.tensorHom (tensorCoalgebraMap f) (tensorCoalgebraMap f) := by
  apply Sigma.hom_ext
  intro n
  change tensorCoalgebraIncl V n ≫ (tensorCoalgebraMap f ≫ tensorCoalgebraDeconcat W) =
    tensorCoalgebraIncl V n ≫ (tensorCoalgebraDeconcat V ≫
      HomologicalComplex.tensorHom (tensorCoalgebraMap f) (tensorCoalgebraMap f))
  rw [← Category.assoc, tensorCoalgebraIncl_map, Category.assoc,
    tensorCoalgebraIncl_deconcat, ← Category.assoc, tensorCoalgebraIncl_deconcat]
  unfold deconcatComponent
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (splitMap_naturality f n k).symm

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
@[simp]
private theorem counitComponent_zero (V : CochainComplex (ModuleCat R) ℤ) :
    counitComponent V 0 = (tensorCoalgebraUnitIso V).hom :=
  rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
private theorem counitComponent_of_ne (V : CochainComplex (ModuleCat R) ℤ) {n : ℕ}
    (h : n ≠ 0) : counitComponent V n = 0 := by
  match n with
  | 0 => exact absurd rfl h
  | _ + 1 => rfl

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- `tensorCoalgebraMap` preserves the counit projection. -/
theorem tensorCoalgebraMap_counit {V W : CochainComplex (ModuleCat R) ℤ}
    (f : V ⟶ W) :
    tensorCoalgebraMap f ≫ tensorCoalgebraCounit W = tensorCoalgebraCounit V := by
  apply Sigma.hom_ext
  intro n
  change tensorCoalgebraIncl V n ≫ (tensorCoalgebraMap f ≫ tensorCoalgebraCounit W) =
    tensorCoalgebraIncl V n ≫ tensorCoalgebraCounit V
  rw [← Category.assoc, tensorCoalgebraIncl_map, Category.assoc,
    tensorCoalgebraIncl_counit, tensorCoalgebraIncl_counit]
  cases n with
  | zero =>
    simp only [tensorPowMap_zero, counitComponent_zero]
    rfl
  | succ n =>
    rw [counitComponent_of_ne _ (Nat.succ_ne_zero n),
      counitComponent_of_ne _ (Nat.succ_ne_zero n)]
    exact CategoryTheory.Limits.comp_zero

/-- Left counity on each inclusion: only the `(0,n)` split survives.
Private proof helper. -/
private theorem incl_counit_left (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ) :
    deconcatComponent V n ≫
        HomologicalComplex.tensorHom (tensorCoalgebraCounit V) (𝟙 (tensorCoalgebraCarrier V)) =
      tensorCoalgebraIncl V n ≫ (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv := by
  unfold deconcatComponent
  rw [Preadditive.sum_comp]
  let k0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  have hvanish : ∀ k : Fin (n + 1), k ∈ Finset.univ → k ≠ k0 →
      splitMap V n k ≫ HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
        (𝟙 (tensorCoalgebraCarrier V)) = 0 := by
    intro k _ hk
    have hk0 : k0.val = 0 := rfl
    -- Any other split has `k.val ≠ 0`, so its counit leg vanishes.
    have hne : k.val ≠ 0 := by
      intro h0
      apply hk
      apply Fin.ext
      rw [h0, hk0]
    unfold splitMap
    have hι : tensorCoalgebraIncl V k.val ≫ tensorCoalgebraCounit V = 0 := by
      rw [tensorCoalgebraIncl_counit, counitComponent_of_ne V hne]
    have hzero : HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
          (tensorCoalgebraIncl V (n - k.val)) ≫
          HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
            (𝟙 (tensorCoalgebraCarrier V)) = 0 := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom, hι,
        CochainComplex.zero_tensorHom]
    simp only [Category.assoc, hzero, CategoryTheory.Limits.comp_zero]
  have hmem : k0 ∉ (Finset.univ : Finset (Fin (n + 1))) →
      splitMap V n k0 ≫ HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
        (𝟙 (tensorCoalgebraCarrier V)) = 0 :=
    fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single k0 hvanish hmem]
  -- Restate the surviving `(0,n)` split with a named transport proof (by
  -- `rfl`, since `k0` is definitionally `⟨0, _⟩`): this avoids unfolding
  -- `splitMap`, whose inlined `have`s make later index rewrites unsound.
  have h01 : n = 0 + (n - 0) := by omega
  have hsplit0 : splitMap V n k0 =
      eqToHom (congrArg (tensorPowObj V) h01) ≫
        (tensorPowObj_add V 0 (n - 0)).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V 0)
          (tensorCoalgebraIncl V (n - 0)) := rfl
  rw [hsplit0]
  -- Rewrite the index at `h01` too: `h01`'s type mentions `n - 0`, so a
  -- goal-only rewrite cannot abstract it (motive failure). `simp` rewrites
  -- the hypothesis in place, unlike `rw ... at h01 ⊢` (stale-copy failure).
  simp only [Nat.sub_zero] at h01 ⊢
  simp only [Category.assoc,
    HomologicalComplex.tensorHom_comp_tensorHom] at ⊢
  have hι0 : tensorCoalgebraIncl V 0 ≫ tensorCoalgebraCounit V =
      (tensorCoalgebraUnitIso V).hom := by
    rw [tensorCoalgebraIncl_counit, counitComponent_zero]
  rw [hι0]
  simp only [Category.comp_id] at ⊢
  -- Remaining: `(eqToHom + add 0 n).hom ≫ tensorHom unitIso (ι n)`
  -- equals `ι n ≫ L.inv`. Close via `tensorPowObj_add_zero_left`
  -- (which identifies `add 0 n` with the left unitor up to the
  -- `0 + n = n` transport) and left-unitor naturality along `ι n`.
  have h_add := tensorPowObj_add_zero_left V n
  have hU : (tensorCoalgebraUnitIso V).hom = 𝟙 _ := rfl
  rw [hU]
  change eqToHom (congrArg (tensorPowObj V) (Nat.zero_add n).symm) ≫
      (tensorPowObj_add V 0 n).hom ≫
        HomologicalComplex.tensorHom (𝟙 _) (tensorCoalgebraIncl V n) =
      tensorCoalgebraIncl V n ≫ (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv
  have h1 : eqToHom (congrArg (tensorPowObj V) (Nat.zero_add n).symm) ≫
      (tensorPowObj_add V 0 n).hom ≫
      (HomologicalComplex.leftUnitor (tensorPowObj V n)).hom = 𝟙 _ := by
    rw [h_add]
    simp
  -- Both sides compose with the left unitor to `𝟙` (`h1`), hence equal its
  -- inverse by uniqueness of inverses; no manual `Eq.rec` motive.
  have hback : (HomologicalComplex.leftUnitor (tensorPowObj V n)).inv =
      eqToHom (congrArg (tensorPowObj V) (Nat.zero_add n).symm) ≫
        (tensorPowObj_add V 0 n).hom := by
    simpa using IsIso.inv_eq_of_inv_hom_id
      (f := (HomologicalComplex.leftUnitor (tensorPowObj V n)).hom)
      (g := eqToHom (congrArg (tensorPowObj V) (Nat.zero_add n).symm) ≫
        (tensorPowObj_add V 0 n).hom) h1
  have hE_back : eqToHom (congrArg (tensorPowObj V) (Nat.zero_add n).symm) ≫
      (tensorPowObj_add V 0 n).hom =
      (HomologicalComplex.leftUnitor (tensorPowObj V n)).inv :=
    hback.symm
  have h_nat_inv : tensorCoalgebraIncl V n ≫
      (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv =
      (HomologicalComplex.leftUnitor (tensorPowObj V n)).inv ≫
        HomologicalComplex.tensorHom (𝟙 _) (tensorCoalgebraIncl V n) :=
    CategoryTheory.MonoidalCategory.leftUnitor_inv_naturality _
  have e_final : eqToHom (congrArg (tensorPowObj V) (Nat.zero_add n).symm) ≫
        (tensorPowObj_add V 0 n).hom ≫
        HomologicalComplex.tensorHom (𝟙 _) (tensorCoalgebraIncl V n) =
      tensorCoalgebraIncl V n ≫ (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv := by
    rw [← Category.assoc, hE_back]
    exact h_nat_inv.symm
  exact e_final

/-- Right counity on each inclusion: only the `(n,0)` split survives.
Private proof helper. -/
private theorem incl_counit_right (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ) :
    deconcatComponent V n ≫
        HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
          (tensorCoalgebraCounit V) =
      tensorCoalgebraIncl V n ≫
        (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv := by
  unfold deconcatComponent
  rw [Preadditive.sum_comp]
  let k1 : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hvanish : ∀ k : Fin (n + 1), k ∈ Finset.univ → k ≠ k1 →
      splitMap V n k ≫ HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
        (tensorCoalgebraCounit V) = 0 := by
    intro k _ hk
    have hk1 : k1.val = n := rfl
    have hle : k.val ≤ n := Nat.le_of_lt_succ k.is_lt
    have hne : n - k.val ≠ 0 := by
      intro h0
      apply hk
      have hval : k.val = n := by omega
      apply Fin.ext
      rw [hval, hk1]
    unfold splitMap
    have hι : tensorCoalgebraIncl V (n - k.val) ≫ tensorCoalgebraCounit V = 0 := by
      rw [tensorCoalgebraIncl_counit, counitComponent_of_ne V hne]
    have hzero : HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
          (tensorCoalgebraIncl V (n - k.val)) ≫
          HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
            (tensorCoalgebraCounit V) = 0 := by
      rw [HomologicalComplex.tensorHom_comp_tensorHom]
      simp only [Category.comp_id]
      rw [hι, CochainComplex.tensorHom_zero]
    simp only [Category.assoc, hzero, CategoryTheory.Limits.comp_zero]
  have hmem : k1 ∉ (Finset.univ : Finset (Fin (n + 1))) →
      splitMap V n k1 ≫ HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
        (tensorCoalgebraCounit V) = 0 :=
    fun h => absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single k1 hvanish hmem]
  -- Clean the surviving `(n,0)` split: unfold `splitMap`, normalize
  -- `k1.val = n` and `n - n = 0`, fuse the tensor factors, and rewrite the
  -- degree-0 counit leg to the unit iso.
  -- `k1` is a let-bound literal pair: substitute its value *before* unfolding
  -- `splitMap`, so the later index rewrites see constructor-form indices and
  -- match syntactically (rewriting through the `eqToHom` motive fails).
  -- Same named-transport restatement as the left survivor.
  have hnn : n - n = 0 := by omega
  have hR1 : n = n + (n - n) := by omega
  have hsplitR : splitMap V n k1 =
      eqToHom (congrArg (tensorPowObj V) hR1) ≫
        (tensorPowObj_add V n (n - n)).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V n)
          (tensorCoalgebraIncl V (n - n)) := rfl
  -- Normalize the survivor to `0` indices up front (goal-directed, so the
  -- motive is trivially well-typed); everything downstream then mirrors
  -- the already-working left side.
  have hR1' : n = n + 0 := by omega
  have hsplitR0 : splitMap V n k1 =
      eqToHom (congrArg (tensorPowObj V) hR1') ≫
        (tensorPowObj_add V n 0).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V n)
          (tensorCoalgebraIncl V 0) :=
    Eq.rec (motive := fun x h => splitMap V n k1 =
        eqToHom (congrArg (tensorPowObj V)
          (hR1.trans (congrArg (fun y => n + y) h))) ≫
          (tensorPowObj_add V n x).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V n) (tensorCoalgebraIncl V x))
      hsplitR hnn
  rw [hsplitR0]
  -- The survivor below is already `0`-indexed (`hsplitR0`), so no index
  -- rewrite is needed at all: the goal mentions `hR1'` (whose proof is
  -- `0`-based), and only `n - 0`-style definitional unfolding applies.
  simp only [Category.assoc,
    HomologicalComplex.tensorHom_comp_tensorHom] at ⊢
  -- The survivor is `0`-indexed now, so the degree-`0` leg is directly the
  -- unit iso (same as the left side).
  have hleg0 : tensorCoalgebraIncl V 0 ≫ tensorCoalgebraCounit V =
      (tensorCoalgebraUnitIso V).hom := by
    rw [tensorCoalgebraIncl_counit, counitComponent_zero]
  rw [hleg0]
  simp only [Category.comp_id] at ⊢
  -- Remaining: `(eqToHom + add n 0).hom ≫ tensorHom (ι n) unitIso`
  -- equals `ι n ≫ R.inv`. Close via `tensorPowObj_add_zero_right`
  -- (which identifies `add n 0` with the right unitor up to the
  -- `n + 0 = n` transport) and right-unitor naturality along `ι n`.
  have h_add := tensorPowObj_add_zero_right V n
  have hU : (tensorCoalgebraUnitIso V).hom = 𝟙 _ := rfl
  rw [hU]
  change eqToHom (congrArg (tensorPowObj V) hR1') ≫
      (tensorPowObj_add V n 0).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V n) (𝟙 _) =
      tensorCoalgebraIncl V n ≫ (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv
  have hE_back' : eqToHom (congrArg (tensorPowObj V) hR1') ≫
      (tensorPowObj_add V n 0).hom =
      (HomologicalComplex.rightUnitor (tensorPowObj V n)).inv := by
    have h1' : eqToHom (congrArg (tensorPowObj V) hR1') ≫
        (tensorPowObj_add V n 0).hom ≫
        (HomologicalComplex.rightUnitor (tensorPowObj V n)).hom = 𝟙 _ := by
      rw [h_add]
      simp
    -- Both sides compose with the right unitor to `𝟙` (`h1'`), hence equal
    -- its inverse by uniqueness of inverses.
    have hbackR : (HomologicalComplex.rightUnitor (tensorPowObj V n)).inv =
        eqToHom (congrArg (tensorPowObj V) hR1') ≫
          (tensorPowObj_add V n 0).hom := by
      simpa using IsIso.inv_eq_of_inv_hom_id
        (f := (HomologicalComplex.rightUnitor (tensorPowObj V n)).hom)
        (g := eqToHom (congrArg (tensorPowObj V) hR1') ≫
          (tensorPowObj_add V n 0).hom) h1'
    exact hbackR.symm
  have h_nat_inv : tensorCoalgebraIncl V n ≫
      (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv =
      (HomologicalComplex.rightUnitor (tensorPowObj V n)).inv ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V n) (𝟙 _) :=
    CategoryTheory.MonoidalCategory.rightUnitor_inv_naturality _
  have e_finalR : eqToHom (congrArg (tensorPowObj V) hR1') ≫
        (tensorPowObj_add V n 0).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V n) (𝟙 _) =
      tensorCoalgebraIncl V n ≫
        (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv := by
    rw [← Category.assoc, hE_back']
    exact h_nat_inv.symm
  exact e_finalR

section

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Fuse a right-leg index change through `tensorPowObj_add`: after `cases`
on both equations every transport is `rfl`-shaped and `simp` closes.
Private proof helper. -/
private theorem fuse_left (V : CochainComplex (ModuleCat R) ℤ) (m a x y : ℕ)
    (e : m = a + x) (h : x = y) :
    eqToHom (congrArg (tensorPowObj V) e) ≫ (tensorPowObj_add V a x).hom ≫
      HomologicalComplex.tensorHom (𝟙 _)
        (eqToHom (congrArg (tensorPowObj V) h)) =
    eqToHom (congrArg (tensorPowObj V) (e.trans (congrArg (a + ·) h))) ≫
      (tensorPowObj_add V a y).hom := by
  cases e
  cases h
  simp [HomologicalComplex.tensorHom_id_id]

omit [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).obj X)]
  [∀ (X : ModuleCat R),
  PreservesColimit (Functor.empty.{0} (ModuleCat R))
    ((curriedTensor (ModuleCat R)).flip.obj X)] [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
/-- Fuse a left-leg index change through `tensorPowObj_add`. Mirror of
`fuse_left`. Private proof helper. -/
private theorem fuse_outer (V : CochainComplex (ModuleCat R) ℤ) (m a a' x : ℕ)
    (e : m = a + x) (h : a = a') :
    eqToHom (congrArg (tensorPowObj V) e) ≫ (tensorPowObj_add V a x).hom ≫
      HomologicalComplex.tensorHom (eqToHom (congrArg (tensorPowObj V) h))
        (𝟙 _) =
    eqToHom (congrArg (tensorPowObj V) (e.trans (congrArg (· + x) h))) ≫
      (tensorPowObj_add V a' x).hom := by
  cases e
  cases h
  simp [HomologicalComplex.tensorHom_id_id]

end

/-- Triple term for coassociativity: `a + b + c = n` route through
`add a (b + c)` and `add b c`, then inclusions. Private helper. -/
private noncomputable def tripleLeft (V : CochainComplex (ModuleCat R) ℤ) (n a b c : ℕ)
    (h : a + b + c = n) :
    tensorPowObj V n ⟶
      HomologicalComplex.tensorObj (tensorCoalgebraCarrier V)
        (HomologicalComplex.tensorObj (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)) :=
  eqToHom (congrArg (tensorPowObj V) (by omega : n = a + (b + c))) ≫
    (tensorPowObj_add V a (b + c)).hom ≫
    HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
      ((tensorPowObj_add V b c).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c))

/-- Triple term for the right-associated route. Private helper. -/
private noncomputable def tripleRight (V : CochainComplex (ModuleCat R) ℤ) (n a b c : ℕ)
    (h : a + b + c = n) :
    tensorPowObj V n ⟶
      HomologicalComplex.tensorObj (tensorCoalgebraCarrier V)
        (HomologicalComplex.tensorObj (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)) :=
  eqToHom (congrArg (tensorPowObj V) h.symm) ≫
    (tensorPowObj_add V (a + b) c).hom ≫
    HomologicalComplex.tensorHom ((tensorPowObj_add V a b).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V a) (tensorCoalgebraIncl V b))
      (tensorCoalgebraIncl V c) ≫
    (HomologicalComplex.associator (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)
      (tensorCoalgebraCarrier V)).hom

/-- The two triple routes agree via `tensorPowObj_add_assoc` and associator
naturality. Private helper. -/
private theorem triple_eq (V : CochainComplex (ModuleCat R) ℤ) (a b c n : ℕ)
    (h : a + b + c = n) :
    tripleLeft V n a b c h = tripleRight V n a b c h := by
  have h_assoc := tensorPowObj_add_assoc V a b c
  have eA_eq : (eqToIso (congrArg (tensorPowObj V) (Nat.add_assoc a b c))).hom =
      eqToHom (congrArg (tensorPowObj V) (Nat.add_assoc a b c)) := rfl
  have h_assoc' : eqToHom (congrArg (tensorPowObj V) (Nat.add_assoc a b c)) ≫
        (tensorPowObj_add V a (b + c)).hom ≫
        HomologicalComplex.tensorHom (𝟙 _)
          ((tensorPowObj_add V b c).hom) =
      (tensorPowObj_add V (a + b) c).hom ≫
        HomologicalComplex.tensorHom ((tensorPowObj_add V a b).hom) (𝟙 _) ≫
        (HomologicalComplex.associator _ _ _).hom := by
    rw [← eA_eq]
    exact h_assoc
  have h_nat := CategoryTheory.MonoidalCategory.associator_naturality
    (tensorCoalgebraIncl V a) (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c)
  have h_nat' : HomologicalComplex.tensorHom
        (HomologicalComplex.tensorHom (tensorCoalgebraIncl V a) (tensorCoalgebraIncl V b))
        (tensorCoalgebraIncl V c) ≫
        (HomologicalComplex.associator (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)
          (tensorCoalgebraCarrier V)).hom =
      (HomologicalComplex.associator (tensorPowObj V a) (tensorPowObj V b)
        (tensorPowObj V c)).hom ≫
      HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
        (HomologicalComplex.tensorHom (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c)) :=
    h_nat
  -- Split the nested tensor maps so that `h_assoc` can fire forward.
  have hT1 : HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
        ((tensorPowObj_add V b c).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c)) =
      HomologicalComplex.tensorHom (𝟙 _) ((tensorPowObj_add V b c).hom) ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
          (HomologicalComplex.tensorHom (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c)) := by
    conv_lhs => rw [← Category.id_comp (tensorCoalgebraIncl V a)]
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
  have hT2 : HomologicalComplex.tensorHom ((tensorPowObj_add V a b).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V a) (tensorCoalgebraIncl V b))
        (tensorCoalgebraIncl V c) =
      HomologicalComplex.tensorHom ((tensorPowObj_add V a b).hom) (𝟙 _) ≫
        HomologicalComplex.tensorHom
          (HomologicalComplex.tensorHom (tensorCoalgebraIncl V a) (tensorCoalgebraIncl V b))
          (tensorCoalgebraIncl V c) := by
    conv_lhs => rw [← Category.id_comp (tensorCoalgebraIncl V c)]
    rw [HomologicalComplex.tensorHom_comp_tensorHom]
  -- Bridge the head transports: `n = a + (b + c)` via `n = (a + b) + c`.
  have hbridge : eqToHom (congrArg (tensorPowObj V) (by omega : n = a + (b + c))) =
      eqToHom (congrArg (tensorPowObj V) h.symm) ≫
        eqToHom (congrArg (tensorPowObj V) (Nat.add_assoc a b c)) := by
    rw [eqToHom_trans]
  unfold tripleLeft tripleRight
  calc eqToHom (congrArg (tensorPowObj V) (by omega : n = a + (b + c))) ≫
        (tensorPowObj_add V a (b + c)).hom ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
          ((tensorPowObj_add V b c).hom ≫
            HomologicalComplex.tensorHom (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c))
      = eqToHom (congrArg (tensorPowObj V) (by omega : n = a + (b + c))) ≫
        (tensorPowObj_add V a (b + c)).hom ≫
        (HomologicalComplex.tensorHom (𝟙 _) ((tensorPowObj_add V b c).hom) ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
            (HomologicalComplex.tensorHom (tensorCoalgebraIncl V b)
              (tensorCoalgebraIncl V c))) := by
        rw [hT1]
    _ = eqToHom (congrArg (tensorPowObj V) h.symm) ≫
        ((eqToHom (congrArg (tensorPowObj V) (Nat.add_assoc a b c)) ≫
          (tensorPowObj_add V a (b + c)).hom ≫
          HomologicalComplex.tensorHom (𝟙 _) ((tensorPowObj_add V b c).hom)) ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
          (HomologicalComplex.tensorHom (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c))) := by
        rw [hbridge]
        simp only [Category.assoc]
    _ = eqToHom (congrArg (tensorPowObj V) h.symm) ≫
        ((tensorPowObj_add V (a + b) c).hom ≫
          HomologicalComplex.tensorHom ((tensorPowObj_add V a b).hom) (𝟙 _) ≫
          (HomologicalComplex.associator _ _ _).hom) ≫
        HomologicalComplex.tensorHom (tensorCoalgebraIncl V a)
          (HomologicalComplex.tensorHom (tensorCoalgebraIncl V b) (tensorCoalgebraIncl V c)) := by
        rw [h_assoc']
    _ = eqToHom (congrArg (tensorPowObj V) h.symm) ≫
        (tensorPowObj_add V (a + b) c).hom ≫
        HomologicalComplex.tensorHom ((tensorPowObj_add V a b).hom ≫
            HomologicalComplex.tensorHom (tensorCoalgebraIncl V a) (tensorCoalgebraIncl V b))
          (tensorCoalgebraIncl V c) ≫
        (HomologicalComplex.associator (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)
          (tensorCoalgebraCarrier V)).hom := by
        rw [hT2]
        simp only [Category.assoc]
        rw [← h_nat']

/-- Coassociativity on each inclusion via `tensorPowObj_add_assoc`.
Private proof helper. -/
private theorem incl_coassoc (V : CochainComplex (ModuleCat R) ℤ) (n : ℕ) :
    deconcatComponent V n ≫
        HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraDeconcat V) =
      deconcatComponent V n ≫
        HomologicalComplex.tensorHom (tensorCoalgebraDeconcat V)
          (𝟙 (tensorCoalgebraCarrier V)) ≫
        (HomologicalComplex.associator (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)
          (tensorCoalgebraCarrier V)).hom := by
  unfold deconcatComponent
  rw [Preadditive.sum_comp, Preadditive.sum_comp]
  have hL : ∀ k : Fin (n + 1),
      splitMap V n k ≫
        HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraDeconcat V) =
      ∑ l : Fin ((n - k.val) + 1),
        tripleLeft V n k.val l.val ((n - k.val) - l.val)
          (by omega : k.val + l.val + ((n - k.val) - l.val) = n) := by
    intro k
    have h_le : k.val ≤ n := Nat.le_of_lt_succ k.is_lt
    have hn1 : n = k.val + (n - k.val) := (Nat.add_sub_cancel' h_le).symm
    have hsplitO : splitMap V n k =
        eqToHom (congrArg (tensorPowObj V) hn1) ≫
          (tensorPowObj_add V k.val (n - k.val)).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
            (tensorCoalgebraIncl V (n - k.val)) := rfl
    rw [hsplitO]
    simp only [Category.assoc, HomologicalComplex.tensorHom_comp_tensorHom,
      Category.comp_id, tensorCoalgebraIncl_deconcat]
    unfold deconcatComponent
    rw [HomologicalComplex.tensorHom_sum, Preadditive.comp_sum, Preadditive.comp_sum]
    apply Finset.sum_congr rfl
    intro l _
    have h2 : (n - k.val) = l.val + ((n - k.val) - l.val) :=
      (Nat.add_sub_cancel' (Nat.le_of_lt_succ l.is_lt)).symm
    have hsplitI : splitMap V (n - k.val) l =
        eqToHom (congrArg (tensorPowObj V) h2) ≫
          (tensorPowObj_add V l.val ((n - k.val) - l.val)).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V l.val)
            (tensorCoalgebraIncl V ((n - k.val) - l.val)) := rfl
    rw [hsplitI]
    unfold tripleLeft
    have hTk : HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
          (eqToHom (congrArg (tensorPowObj V) h2) ≫
            (tensorPowObj_add V l.val ((n - k.val) - l.val)).hom ≫
            HomologicalComplex.tensorHom (tensorCoalgebraIncl V l.val)
              (tensorCoalgebraIncl V ((n - k.val) - l.val))) =
        HomologicalComplex.tensorHom (𝟙 _)
            (eqToHom (congrArg (tensorPowObj V) h2)) ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
            ((tensorPowObj_add V l.val ((n - k.val) - l.val)).hom ≫
              HomologicalComplex.tensorHom (tensorCoalgebraIncl V l.val)
                (tensorCoalgebraIncl V ((n - k.val) - l.val))) := by
      conv_lhs => rw [← Category.id_comp (tensorCoalgebraIncl V k.val)]
      rw [HomologicalComplex.tensorHom_comp_tensorHom]
    rw [hTk]
    simp only [← Category.assoc]
    -- Split off the trailing leg structurally, then close the fused prefix by
    -- the transport lemma (`exact` unifies the `eqToHom` proofs by proof
    -- irrelevance, which `rw` matching cannot do).
    congr 1
    · exact fuse_left V n k.val (n - k.val) (l.val + ((n - k.val) - l.val)) hn1 h2
  have hR : ∀ k : Fin (n + 1),
      splitMap V n k ≫
        HomologicalComplex.tensorHom (tensorCoalgebraDeconcat V)
          (𝟙 (tensorCoalgebraCarrier V)) ≫
        (HomologicalComplex.associator (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)
          (tensorCoalgebraCarrier V)).hom =
      ∑ l : Fin (k.val + 1),
        tripleRight V n l.val (k.val - l.val) (n - k.val)
          (by omega : l.val + (k.val - l.val) + (n - k.val) = n) := by
    intro k
    have h_le : k.val ≤ n := Nat.le_of_lt_succ k.is_lt
    have hn1 : n = k.val + (n - k.val) := (Nat.add_sub_cancel' h_le).symm
    have hsplitO : splitMap V n k =
        eqToHom (congrArg (tensorPowObj V) hn1) ≫
          (tensorPowObj_add V k.val (n - k.val)).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
            (tensorCoalgebraIncl V (n - k.val)) := rfl
    rw [hsplitO]
    -- Right-nesting would pair the trailing associator with the wrong factor,
    -- so reassociate only the `t1 ≫ tD` prefix via a use-site equation
    -- (elaborated against its stated type, no `conv` navigation).
    have hAs : ((eqToHom (congrArg (tensorPowObj V) hn1) ≫
          (tensorPowObj_add V k.val (n - k.val)).hom) ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
            (tensorCoalgebraIncl V (n - k.val))) ≫
          HomologicalComplex.tensorHom (tensorCoalgebraDeconcat V)
            (𝟙 (tensorCoalgebraCarrier V)) =
        (eqToHom (congrArg (tensorPowObj V) hn1) ≫
          (tensorPowObj_add V k.val (n - k.val)).hom) ≫
          (HomologicalComplex.tensorHom (tensorCoalgebraIncl V k.val)
              (tensorCoalgebraIncl V (n - k.val)) ≫
            HomologicalComplex.tensorHom (tensorCoalgebraDeconcat V)
              (𝟙 (tensorCoalgebraCarrier V))) :=
      Category.assoc _ _ _
    -- Step through `hAs` by `trans` (defeq unification of its left side with
    -- the goal, no `rw` motive matching), then fuse with small-pattern rewrites.
    -- Step through `hAs` under the trailing associator by unification
    -- (`congrArg` + `trans`: no `rw` motive matching).
    refine (congrArg (· ≫ (HomologicalComplex.associator (tensorCoalgebraCarrier V)
      (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)).hom) hAs).trans ?_
    rw [HomologicalComplex.tensorHom_comp_tensorHom, Category.comp_id,
      tensorCoalgebraIncl_deconcat]
    unfold deconcatComponent
    rw [HomologicalComplex.sum_tensorHom, Preadditive.comp_sum, Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro l _
    have h2' : k.val = l.val + (k.val - l.val) :=
      (Nat.add_sub_cancel' (Nat.le_of_lt_succ l.is_lt)).symm
    have hsplitI : splitMap V k.val l =
        eqToHom (congrArg (tensorPowObj V) h2') ≫
          (tensorPowObj_add V l.val (k.val - l.val)).hom ≫
          HomologicalComplex.tensorHom (tensorCoalgebraIncl V l.val)
            (tensorCoalgebraIncl V (k.val - l.val)) := rfl
    rw [hsplitI]
    unfold tripleRight
    have hTk2 : HomologicalComplex.tensorHom
          (eqToHom (congrArg (tensorPowObj V) h2') ≫
            (tensorPowObj_add V l.val (k.val - l.val)).hom ≫
            HomologicalComplex.tensorHom (tensorCoalgebraIncl V l.val)
              (tensorCoalgebraIncl V (k.val - l.val)))
          (tensorCoalgebraIncl V (n - k.val)) =
        HomologicalComplex.tensorHom
            (eqToHom (congrArg (tensorPowObj V) h2')) (𝟙 _) ≫
          HomologicalComplex.tensorHom
            ((tensorPowObj_add V l.val (k.val - l.val)).hom ≫
              HomologicalComplex.tensorHom (tensorCoalgebraIncl V l.val)
                (tensorCoalgebraIncl V (k.val - l.val)))
            (tensorCoalgebraIncl V (n - k.val)) := by
      conv_lhs => rw [← Category.id_comp (tensorCoalgebraIncl V (n - k.val))]
      rw [HomologicalComplex.tensorHom_comp_tensorHom]
    rw [hTk2]
    simp only [← Category.assoc]
    -- Fuse the prefix structurally: two `congr` splits peel the trailing
    -- associator and the fused factor (`rfl` goals auto-close).
    congr 1
    · congr 1
      · exact fuse_outer V n k.val (l.val + (k.val - l.val)) (n - k.val) hn1 h2'
  rw [Finset.sum_congr rfl (fun k _ => hL k),
    Finset.sum_congr rfl (fun k _ => hR k)]
  have h_sigma_L : (∑ k : Fin (n + 1), ∑ l : Fin ((n - k.val) + 1),
      tripleLeft V n k.val l.val ((n - k.val) - l.val)
        (by omega : k.val + l.val + ((n - k.val) - l.val) = n)) =
      Finset.sum (Finset.sigma Finset.univ
        -- Parenthesized body: a bare trailing `: T` ascribes the whole `fun`,
        -- leaving `k` out of scope in the index expression.
        (fun k : Fin (n + 1) => (Finset.univ : Finset (Fin (n - k.val + 1)))))
        (fun p => tripleLeft V n p.1.val p.2.val ((n - p.1.val) - p.2.val)
          (by omega : p.1.val + p.2.val + ((n - p.1.val) - p.2.val) = n)) := by
    rw [Finset.sum_sigma']
  have h_sigma_R : (∑ k : Fin (n + 1), ∑ l : Fin (k.val + 1),
      tripleRight V n l.val (k.val - l.val) (n - k.val)
        (by omega : l.val + (k.val - l.val) + (n - k.val) = n)) =
      Finset.sum (Finset.sigma Finset.univ
        (fun k : Fin (n + 1) => (Finset.univ : Finset (Fin (k.val + 1)))))
        (fun p => tripleRight V n p.2.val (p.1.val - p.2.val) (n - p.1.val)
          (by omega : p.2.val + (p.1.val - p.2.val) + (n - p.1.val) = n)) := by
    rw [Finset.sum_sigma']
  rw [h_sigma_L, h_sigma_R]
  -- Reindex `(a, b) ↦ (a + b, a)` with the explicit inverse `(k, l) ↦ (l, k - l)`.
  -- Both round trips are pure val-level arithmetic closed by `omega` rewriting.
  -- The two maps are given explicitly (standard `sum_bij'` usage); the five
  -- remaining goals are the membership and round-trip proofs.
  refine Finset.sum_bij'
    (fun (p : Σ k : Fin (n + 1), Fin (n - k.val + 1)) _ =>
      (⟨(⟨p.1.val + p.2.val,
        by have h1 := p.1.2; have h2 := p.2.2; omega⟩ : Fin (n + 1)),
      (⟨p.1.val, by omega⟩ : Fin (p.1.val + p.2.val + 1))⟩ :
      Σ k : Fin (n + 1), Fin (k.val + 1)))
    (fun (q : Σ k : Fin (n + 1), Fin (k.val + 1)) _ =>
      (⟨(⟨q.2.val,
        by have h1 := q.1.2; have h2 := q.2.2; omega⟩ : Fin (n + 1)),
      (⟨q.1.val - q.2.val,
        by have h1 := q.1.2; have h2 := q.2.2; omega⟩ :
        Fin (n - q.2.val + 1))⟩ :
      Σ k : Fin (n + 1), Fin (n - k.val + 1)))
    ?_ ?_ ?_ ?_ ?_
  · intro p _
    simp
  · intro q _
    simp
  · intro p _
    obtain ⟨a, b⟩ := p
    have e : a.val + b.val - a.val = b.val := by
      have h1 := a.2
      have h2 := b.2
      omega
    simp only [e]
  · intro q _
    obtain ⟨k, l⟩ := q
    have e : l.val + (k.val - l.val) = k.val := by
      have h1 := k.2
      have h2 := l.2
      omega
    simp only [Sigma.mk.injEq, e]
    refine ⟨trivial, (Fin.heq_ext_iff ?_).mpr rfl⟩
    omega
  · intro p _
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    have e1 : a + b - a = b := by omega
    have e2 : n - (a + b) = (n - a) - b := by omega
    simp only [e1, e2]
    exact triple_eq V _ _ _ _ _

/-- `ComonObj` instance for the tensor coalgebra carrier. -/
noncomputable instance tensorCoalgebraComonObj (V : CochainComplex (ModuleCat R) ℤ) :
    ComonObj (tensorCoalgebraCarrier V) where
  counit := tensorCoalgebraCounit V
  comul := tensorCoalgebraDeconcat V
  counit_comul := by
    change tensorCoalgebraDeconcat V ≫
      HomologicalComplex.tensorHom (tensorCoalgebraCounit V) (𝟙 (tensorCoalgebraCarrier V)) =
      (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv
    apply Sigma.hom_ext
    intro n
    change tensorCoalgebraIncl V n ≫ (tensorCoalgebraDeconcat V ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
              (𝟙 (tensorCoalgebraCarrier V))) =
        tensorCoalgebraIncl V n ≫
            (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv
    calc tensorCoalgebraIncl V n ≫ (tensorCoalgebraDeconcat V ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
              (𝟙 (tensorCoalgebraCarrier V)))
        = deconcatComponent V n ≫
            HomologicalComplex.tensorHom (tensorCoalgebraCounit V)
              (𝟙 (tensorCoalgebraCarrier V)) := by
          rw [← Category.assoc, tensorCoalgebraIncl_deconcat]
      _ = tensorCoalgebraIncl V n ≫
            (HomologicalComplex.leftUnitor (tensorCoalgebraCarrier V)).inv :=
          incl_counit_left V n
  comul_counit := by
    change tensorCoalgebraDeconcat V ≫
      HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraCounit V) =
      (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv
    apply Sigma.hom_ext
    intro n
    calc tensorCoalgebraIncl V n ≫ (tensorCoalgebraDeconcat V ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
              (tensorCoalgebraCounit V))
        = deconcatComponent V n ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
              (tensorCoalgebraCounit V) := by
          rw [← Category.assoc, tensorCoalgebraIncl_deconcat]
      _ = tensorCoalgebraIncl V n ≫
            (HomologicalComplex.rightUnitor (tensorCoalgebraCarrier V)).inv :=
          incl_counit_right V n
  comul_assoc := by
    change tensorCoalgebraDeconcat V ≫
      HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V)) (tensorCoalgebraDeconcat V) =
      tensorCoalgebraDeconcat V ≫
        HomologicalComplex.tensorHom (tensorCoalgebraDeconcat V)
          (𝟙 (tensorCoalgebraCarrier V)) ≫
        (HomologicalComplex.associator (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)
          (tensorCoalgebraCarrier V)).hom
    apply Sigma.hom_ext
    intro n
    calc tensorCoalgebraIncl V n ≫ (tensorCoalgebraDeconcat V ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
              (tensorCoalgebraDeconcat V))
        = deconcatComponent V n ≫
            HomologicalComplex.tensorHom (𝟙 (tensorCoalgebraCarrier V))
              (tensorCoalgebraDeconcat V) := by
          rw [← Category.assoc, tensorCoalgebraIncl_deconcat]
      _ = deconcatComponent V n ≫
            HomologicalComplex.tensorHom (tensorCoalgebraDeconcat V)
              (𝟙 (tensorCoalgebraCarrier V)) ≫
            (HomologicalComplex.associator (tensorCoalgebraCarrier V)
              (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)).hom :=
          incl_coassoc V n
      _ = tensorCoalgebraIncl V n ≫ (tensorCoalgebraDeconcat V ≫
            HomologicalComplex.tensorHom (tensorCoalgebraDeconcat V)
              (𝟙 (tensorCoalgebraCarrier V)) ≫
            (HomologicalComplex.associator (tensorCoalgebraCarrier V)
              (tensorCoalgebraCarrier V) (tensorCoalgebraCarrier V)).hom) := by
          rw [← Category.assoc, ← Category.assoc, tensorCoalgebraIncl_deconcat]
          simp only [Category.assoc]

/-- `tensorCoalgebraMap` is a comonoid morphism for the tensor coalgebra
comonoid structures. -/
noncomputable instance tensorCoalgebraMap_isComonHom
    {V W : CochainComplex (ModuleCat R) ℤ} (f : V ⟶ W) :
    IsComonHom (tensorCoalgebraMap f) where
  hom_counit := tensorCoalgebraMap_counit f
  hom_comul := tensorCoalgebraMap_deconcat f

/-- Tensor coalgebra as a comonoid-valued functor. -/
noncomputable def tensorCoalgebraFunctor :
    CochainComplex (ModuleCat R) ℤ ⥤ Comon (CochainComplex (ModuleCat R) ℤ) where
  obj V := Comon.mk (tensorCoalgebraCarrier V)
  map f := Comon.Hom.mk' (tensorCoalgebraMap f)
    (tensorCoalgebraMap_counit f) (tensorCoalgebraMap_deconcat f)
  map_id V := by
    ext
    simp [tensorCoalgebraMap_id]
  map_comp f g := by
    ext
    simp [tensorCoalgebraMap_comp]

end CochainComplex
