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

public import MathlibExt.CategoryTheory.Comonad.CobarCosimplicial
public import MathlibExt.CategoryTheory.Comonad.CobarFunctorial
public import MathlibExt.AlgebraicTopology.SimplicialObject.DataAugmented
public import MathlibExt.AlgebraicTopology.SimplicialObject.ToAugmented

/-!
# Cobar coaugmentation via cobalanced copairings

For the cobar source and coface conventions, see `Comonad.Cobar`.

`CobalancedCopairing G R L` packages the coaugmentation data for the two-sided
cobar `C(G, R, L)`: a source functor `Q : A ⥤ D` with a degree-zero copairing
`p : Q ⟶ C₀` equalizing the two degree-one cofaces, equivalently the pointwise
coaction equation `p ≫ R.coaction = p ≫ R.map L.coaction`. It induces the
opposite-data hom, the augmented opposite data, and the genuine coaugmented
cosimplicial object, with functorial maps from a degree-zero square. The general
two-sided cobar has no canonical coaugmentation without such cobalanced-copairing
data.

Duality orientation: everything categorical is developed in the opposite
category `(A ⥤ D)ᵒᵖ` through `cobarDataOp G R L` and the generic
`SimplicialObject.Data` API (`IsBalanced`, `balancedHom`, `Augmented`,
`toSimplicialAugmented`), then transported to genuine coaugmented cosimplicial
objects by the existing chain `SimplicialObject.Augmented.rightOp` followed by
`CosimplicialObject.Augmented.whiskeringObj` along `unopUnop`. No arbitrary
simplex-map naturality is proved by hand. Note the `Comma` orientation flip:
for cosimplicial `Augmented`, `point` is the left projection and `drop` the
right projection, opposite to the simplicial case.

The interface is strong enough for the two immediate dg consumers to remove
their explicit cosimplicial-coaugmentation inputs (the hom is built here
from the equalizer condition via `Data.balancedHom`, not taken as input).

No adjunction, totalization, normalization, equalizer construction, or dg
specialization is claimed here.
-/

@[expose] public section

namespace CategoryTheory
namespace Comonad

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {A : Type u₃} [Category.{v₃} A]

variable {G : Comonad C} {R : RightComodule G D} {L : LeftComodule A G}

open SimplicialObject

/-- Unbundled cobalancing predicate for the two-sided cobar.
It equalizes the two degree-one cobar cofaces by reusing the generic
`SimplicialObject.Data.IsBalanced` predicate on `cobarDataOp G R L`
applied to `p.op`. -/
def IsCobalanced {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0) : Prop :=
  Data.IsBalanced (X := cobarDataOp G R L) p.op

/-- Unfolding of `IsCobalanced p` as opposite-data balancing of `p.op`;
orientation is contravariant via `.op`. -/
theorem isCobalanced_def {Q : A ⥤ D} {p : Q ⟶ cobarObj G R L 0} :
    IsCobalanced (G := G) (R := R) (L := L) p ↔
      Data.IsBalanced (X := cobarDataOp G R L) p.op :=
  Iff.rfl

/-- The cobalancing condition `p ≫ δ⁰ = p ≫ δ¹` is exactly the opposite-data
balancing condition on `p.op`. -/
theorem isCobalanced_iff_coface_eq {Q : A ⥤ D} {p : Q ⟶ cobarObj G R L 0} :
    IsCobalanced (G := G) (R := R) (L := L) p ↔
      p ≫ cobarCoface (G := G) (R := R) (L := L) 0 0 =
        p ≫ cobarCoface (G := G) (R := R) (L := L) 0 1 := by
  constructor
  · intro hp
    have h : (cobarDataOp G R L).δ (0 : Fin 2) ≫ p.op =
        (cobarDataOp G R L).δ (1 : Fin 2) ≫ p.op := hp
    rw [cobarDataOp_δ, cobarDataOp_δ] at h
    have h' : (p ≫ cobarCoface (G := G) (R := R) (L := L) 0 0).op =
        (p ≫ cobarCoface (G := G) (R := R) (L := L) 0 1).op := by
      simpa [op_comp] using h
    exact Quiver.Hom.op_inj h'
  · intro h
    dsimp only [IsCobalanced, Data.IsBalanced]
    rw [cobarDataOp_δ, cobarDataOp_δ]
    have h' := congrArg Quiver.Hom.op h
    simpa [op_comp] using h'

/-- The zeroth public coface applied at `a` is the iterated right coaction.
Stated with the same `OfNat` indices as the coface equation so the rewrite
is syntactic; proved via `cobarCofaceApp_of_val_zero` plus the definitional
coface-app bridge. -/
theorem coface_zero_app_eq (a : A) :
    (cobarCoface (G := G) (R := R) (L := L) 0 0).app a =
      rightCoactionPow G R 0 (L.functor.obj a) := by
  have h0 : (Fin.val (0 : Fin (0 + 2))) = 0 := by decide
  have z0 := cobarCofaceApp_of_val_zero (G := G) (R := R) (L := L)
    (n := 0) (a := a) (i := (0 : Fin (0 + 2))) h0
  have b0 : (cobarCoface (G := G) (R := R) (L := L) 0 0).app a =
      cobarCofaceApp (G := G) (R := R) (L := L) 0 0 a := rfl
  exact b0.trans z0

/-- The last public coface applied at `a` is the left coaction. -/
theorem coface_one_app_eq (a : A) :
    (cobarCoface (G := G) (R := R) (L := L) 0 1).app a =
      R.functor.map ((comonadPow G 0).map (L.coaction.app a)) := by
  have h1 : (Fin.val (1 : Fin (0 + 2))) = 0 + 1 := by decide
  have z1 := cobarCofaceApp_of_val_last (G := G) (R := R) (L := L)
    (n := 0) (a := a) (i := (1 : Fin (0 + 2))) h1
  have b1 : (cobarCoface (G := G) (R := R) (L := L) 0 1).app a =
      cobarCofaceApp (G := G) (R := R) (L := L) 0 1 a := rfl
  exact b1.trans z1

/-- The cobalancing condition is exactly the pointwise coaction equation
`p ≫ R.coaction = p ≫ R.map L.coaction`. -/
theorem isCobalanced_iff_coaction_eq {Q : A ⥤ D} {p : Q ⟶ cobarObj G R L 0} :
    IsCobalanced (G := G) (R := R) (L := L) p ↔
      ∀ (a : A),
        p.app a ≫ R.coaction.app (L.functor.obj a) =
        p.app a ≫ R.functor.map (L.coaction.app a) := by
  constructor
  · intro hp a
    have hface := (isCobalanced_iff_coface_eq (G := G) (R := R) (L := L)).mp hp
    have h_app :
        (p ≫ cobarCoface (G := G) (R := R) (L := L) 0 0).app a =
        (p ≫ cobarCoface (G := G) (R := R) (L := L) 0 1).app a :=
      congrArg (fun (t : Q ⟶ cobarObj G R L 1) => t.app a) hface
    rw [NatTrans.comp_app, NatTrans.comp_app, coface_zero_app_eq,
      coface_one_app_eq, rightCoactionPow_zero] at h_app
    -- `(comonadPow G 0).map` is definitionally the identity map.
    exact h_app
  · intro h
    rw [isCobalanced_iff_coface_eq]
    ext a
    have h_app := h a
    rw [NatTrans.comp_app, NatTrans.comp_app, coface_zero_app_eq,
      coface_one_app_eq, rightCoactionPow_zero]
    exact h_app

/-- Bundled cobalanced copairing for the two-sided cobar `C(G, R, L)`.
It consists of a source functor `Q`, a degree-zero copairing `p : Q ⟶ C₀`,
and the cobalancing proof that `p` equalizes the two degree-one cofaces. -/
structure CobalancedCopairing (G : Comonad C) (R : RightComodule G D)
    (L : LeftComodule A G) where
  source : A ⥤ D
  copairing : source ⟶ cobarObj G R L 0
  cobalanced : IsCobalanced (G := G) (R := R) (L := L) copairing

namespace CobalancedCopairing

variable {G : Comonad C} {R : RightComodule G D} {L : LeftComodule A G}

variable {R' : RightComodule G D} {L' : LeftComodule A G}
variable {R'' : RightComodule G D} {L'' : LeftComodule A G}

/-- Constructor from the pointwise coaction equation, useful and clean. -/
def mkOfCoactionEq {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0)
    (h : ∀ (a : A),
      p.app a ≫ R.coaction.app (L.functor.obj a) =
      p.app a ≫ R.functor.map (L.coaction.app a)) :
    CobalancedCopairing G R L where
  source := Q
  copairing := p
  cobalanced := (isCobalanced_iff_coaction_eq (G := G) (R := R) (L := L)).mpr h

/-- Source projection of `mkOfCoactionEq`: the bundled source is `Q`. -/
@[simp]
theorem mkOfCoactionEq_source {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0)
    (h : ∀ (a : A),
      p.app a ≫ R.coaction.app (L.functor.obj a) =
      p.app a ≫ R.functor.map (L.coaction.app a)) :
    (mkOfCoactionEq (G := G) (R := R) (L := L) p h).source = Q :=
  rfl

/-- Copairing projection of `mkOfCoactionEq`: the bundled copairing is `p`. -/
@[simp]
theorem mkOfCoactionEq_copairing {Q : A ⥤ D} (p : Q ⟶ cobarObj G R L 0)
    (h : ∀ (a : A),
      p.app a ≫ R.coaction.app (L.functor.obj a) =
      p.app a ≫ R.functor.map (L.coaction.app a)) :
    (mkOfCoactionEq (G := G) (R := R) (L := L) p h).copairing = p :=
  rfl

/-- The opposite-data morphism `cobarDataOp G R L ⟶ constData (op source)`
obtained by reusing `Data.balancedHom`. -/
noncomputable def toDataHom (b : CobalancedCopairing G R L) :
    cobarDataOp G R L ⟶ Data.constData (Opposite.op b.source) :=
  Data.balancedHom b.cobalanced

/-- Degree-zero component of `toDataHom` is `b.copairing.op` in the opposite category. -/
@[simp]
theorem toDataHom_app_zero (b : CobalancedCopairing G R L) :
    (b.toDataHom).app 0 = b.copairing.op :=
  rfl

/-- Recursion for `toDataHom`: degree `n + 1` factors through the zeroth opposite coface. -/
@[simp]
theorem toDataHom_app_succ (b : CobalancedCopairing G R L) (n : ℕ) :
    (b.toDataHom).app (n + 1) =
      (cobarDataOp G R L).δ (0 : Fin (n + 2)) ≫ (b.toDataHom).app n :=
  rfl

/-- General component of `toDataHom` as the generic balanced extension of `b.copairing.op`. -/
theorem toDataHom_app (b : CobalancedCopairing G R L) (n : ℕ) :
    (b.toDataHom).app n =
      Data.balancedExtension (X := cobarDataOp G R L) b.copairing.op n :=
  rfl

/-- Coface compatibility via the generic API: every coface followed by the
lower component equals the higher component (in the opposite category). -/
theorem toDataHom_face (b : CobalancedCopairing G R L) (n : ℕ) (i : Fin (n + 2)) :
    (cobarDataOp G R L).δ i ≫ (b.toDataHom).app n = (b.toDataHom).app (n + 1) :=
  Data.balancedExtension_δ b.cobalanced n i

/-- Alternative orientation exposing the `Hom.w_δ` equality. -/
theorem toDataHom_w_δ (b : CobalancedCopairing G R L) {n : ℕ} (i : Fin (n + 2)) :
    (b.toDataHom).app (n + 1) ≫
        (Data.constData (Opposite.op b.source)).δ i =
      (cobarDataOp G R L).δ i ≫ (b.toDataHom).app n := by
  have h := (b.toDataHom).w_δ i
  exact h

/-- Codegeneracy compatibility via the generic API. -/
theorem toDataHom_degen (b : CobalancedCopairing G R L) (n : ℕ) (i : Fin (n + 1)) :
    (cobarDataOp G R L).σ i ≫ (b.toDataHom).app (n + 1) = (b.toDataHom).app n :=
  Data.balancedExtension_σ b.cobalanced n i

/-- Codegeneracy compatibility in `Hom.w_σ` orientation: postcomposing with the
constant-data codegeneracy equals precomposing with the opposite cobar codegeneracy. -/
theorem toDataHom_w_σ (b : CobalancedCopairing G R L) {n : ℕ} (i : Fin (n + 1)) :
    (b.toDataHom).app n ≫
        (Data.constData (Opposite.op b.source)).σ i =
      (cobarDataOp G R L).σ i ≫ (b.toDataHom).app (n + 1) := by
  have h := (b.toDataHom).w_σ i
  exact h

/-- Cat-valued orientation: the degree-zero unop component is the original
copairing. -/
@[simp]
theorem toDataHom_unop_app_zero (b : CobalancedCopairing G R L) :
    ((b.toDataHom).app 0).unop = b.copairing :=
  -- `(b.toDataHom).app 0` is definitionally `b.copairing.op`.
  Quiver.Hom.unop_op _

/-- Cat-valued orientation: higher unop components recurse through the public
zeroth coface. -/
theorem toDataHom_unop_app_succ (b : CobalancedCopairing G R L) (n : ℕ) :
    ((b.toDataHom).app (n + 1)).unop =
      ((b.toDataHom).app n).unop ≫
        cobarCoface (G := G) (R := R) (L := L) n 0 := by
  have h : (b.toDataHom).app (n + 1) =
      (cobarDataOp G R L).δ (0 : Fin (n + 2)) ≫ (b.toDataHom).app n := rfl
  rw [h, cobarDataOp_δ]
  -- `unop_comp` bare (its args are implicit): elaborator unification aligns
  -- the opposite-category instances that tactic matching cannot see through.
  exact unop_comp.trans
    (congrArg (fun t => ((b.toDataHom).app n).unop ≫ t)
      (Quiver.Hom.unop_op _))

/-- The induced augmented opposite data over `(A ⥤ D)ᵒᵖ`. -/
noncomputable def toAugmentedData (b : CobalancedCopairing G R L) :
    Data.Augmented ((A ⥤ D)ᵒᵖ) :=
  Data.Augmented.augment (cobarDataOp G R L) (Opposite.op b.source)
    b.copairing.op b.cobalanced

/-- Left projection of `toAugmentedData` is the opposite cobar data. -/
@[simp]
theorem toAugmentedData_left (b : CobalancedCopairing G R L) :
    (b.toAugmentedData).left = cobarDataOp G R L :=
  rfl

/-- Right projection of `toAugmentedData` is the opposite source functor. -/
@[simp]
theorem toAugmentedData_right (b : CobalancedCopairing G R L) :
    (b.toAugmentedData).right = Opposite.op b.source :=
  rfl

/-- Underlying opposite-data hom of `toAugmentedData` is `b.toDataHom`. -/
@[simp]
theorem toAugmentedData_hom (b : CobalancedCopairing G R L) :
    (b.toAugmentedData).hom = b.toDataHom :=
  rfl

/-- Degree-zero component of the augmented hom is `b.copairing.op`. -/
@[simp]
theorem toAugmentedData_hom_app_zero (b : CobalancedCopairing G R L) :
    (b.toAugmentedData).hom.app 0 = b.copairing.op :=
  rfl

/-- Recursion for the augmented hom through the zeroth opposite coface. -/
@[simp]
theorem toAugmentedData_hom_app_succ (b : CobalancedCopairing G R L) (n : ℕ) :
    (b.toAugmentedData).hom.app (n + 1) =
      (cobarDataOp G R L).δ (0 : Fin (n + 2)) ≫
        (b.toAugmentedData).hom.app n :=
  rfl

/-- Functoriality at the opposite-data level: given comodule morphisms
`fR : R ⟶ R'`, `fL : L ⟶ L'`, a source morphism `q : b.source ⟶ b'.source`,
and the degree-zero square `b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing`,
construct the induced backward map `b'.toAugmentedData ⟶ b.toAugmentedData`.
Uses the generic uniqueness theorem `Data.hom_eq_of_app_zero_eq` to prove the
comma square; no higher coface/codegeneracy compatibility is re-proved. -/
noncomputable def toAugmentedDataMap
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    b'.toAugmentedData ⟶ b.toAugmentedData where
  left := cobarDataOpHom fR fL
  right := q.op
  w := by
    apply Data.hom_eq_of_app_zero_eq
    -- Both sides are definitionally the `op` of the degree-zero square:
    -- data comp/const-functor apps and `op_comp` are all `rfl`.
    exact congrArg Quiver.Hom.op hq

/-- Left component of `toAugmentedDataMap` is the backward opposite-data comparison
`cobarDataOp G R' L' ⟶ cobarDataOp G R L`, contravariant at this opposite-data level in
both comodule variables. -/
@[simp]
theorem toAugmentedDataMap_left
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    (toAugmentedDataMap b b' fR fL q hq).left = cobarDataOpHom fR fL :=
  rfl

/-- Right component of `toAugmentedDataMap` is `q.op`, contravariant in the source map `q`. -/
@[simp]
theorem toAugmentedDataMap_right
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    (toAugmentedDataMap b b' fR fL q hq).right = q.op :=
  rfl

/-- Degree-`n` component of the left map is `(cobarMap fR fL n).op` in the opposite category. -/
@[simp]
theorem toAugmentedDataMap_left_app
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (n : ℕ) :
    (toAugmentedDataMap b b' fR fL q hq).left.app n = (cobarMap fR fL n).op :=
  rfl

/-- The comma square underlying `toAugmentedDataMap`, recorded as a
`Data.Hom` equality, proved via `hom_eq_of_app_zero_eq`. -/
theorem toAugmentedDataMap_w_data
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    cobarDataOpHom fR fL ≫ b.toDataHom =
      b'.toDataHom ≫ (Data.constFunctor (C := (A ⥤ D)ᵒᵖ)).map q.op :=
  (toAugmentedDataMap b b' fR fL q hq).w

/-- Cat-valued forward form of the data square at degree `n`: the form
consumers use after `unop`. -/
theorem toDataHom_unop_naturality
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (n : ℕ) :
    q ≫ ((b'.toDataHom).app n).unop =
      ((b.toDataHom).app n).unop ≫ cobarMap fR fL n := by
  have hdata := toAugmentedDataMap_w_data b b' fR fL q hq
  have hn := congrArg (fun (t : cobarDataOp G R' L' ⟶
      Data.constData (Opposite.op b.source)) => (t.app n).unop) hdata
  -- `unop` of the data square is definitionally the forward square:
  -- data comp/const-functor apps, `unop_comp` and `unop_op` are all `rfl`.
  exact hn.symm

/-- Helper that composes two degree-zero squares into one for
`cobarMap (fR ≫ gR) (fL ≫ gL) 0`. -/
theorem toAugmentedDataMap_comp_hq
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (b'' : CobalancedCopairing G R'' L'')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (gR : R' ⟶ R'') (gL : L' ⟶ L'')
    (q : b.source ⟶ b'.source) (r : b'.source ⟶ b''.source)
    (hq1 : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (hq2 : b'.copairing ≫ cobarMap gR gL 0 = r ≫ b''.copairing) :
    b.copairing ≫ cobarMap (fR ≫ gR) (fL ≫ gL) 0 = (q ≫ r) ≫ b''.copairing := by
  rw [← cobarMap_comp, ← Category.assoc, hq1, Category.assoc, hq2,
    ← Category.assoc]

/-- Genuine coaugmented two-sided cobar obtained by transporting
`toAugmentedData` through `Data.Augmented.toSimplicialAugmented`, then
`SimplicialObject.Augmented.rightOp`, then
`CosimplicialObject.Augmented.whiskeringObj` along `unopUnop`. No simplex-map
naturality is proved by hand. -/
noncomputable def toCosimplicialAugmented (b : CobalancedCopairing G R L) :
    CosimplicialObject.Augmented (A ⥤ D) :=
  (CosimplicialObject.Augmented.whiskeringObj _ _ (unopUnop (A ⥤ D))).obj
    ((Data.Augmented.toSimplicialAugmented b.toAugmentedData).rightOp)

/-- Point of the genuine coaugmented cobar is the source functor `b.source`;
left projection in `CosimplicialObject.Augmented` orientation. -/
@[simp]
theorem toCosimplicialAugmented_point (b : CobalancedCopairing G R L) :
    (CosimplicialObject.Augmented.point.obj (b.toCosimplicialAugmented)) =
      b.source :=
  rfl

/-- Underlying cosimplicial object of the genuine coaugmentation is `twoSidedCobar G R L`;
right projection orientation. -/
@[simp]
theorem toCosimplicialAugmented_drop (b : CobalancedCopairing G R L) :
    (CosimplicialObject.Augmented.drop.obj (b.toCosimplicialAugmented)) =
      twoSidedCobar G R L :=
  rfl

/-- Coaugmentation component at `SimplexCategory.mk n`: the unop of the
opposite-data component. -/
theorem toCosimplicialAugmented_hom_app_mk (b : CobalancedCopairing G R L)
    (n : ℕ) :
    (b.toCosimplicialAugmented).hom.app (SimplexCategory.mk n) =
      ((b.toDataHom).app n).unop := by
  -- Unfold the whiskered transport by definitional unfolding only (the bundle
  -- projections are all `rfl`; the `change` steps below are kernel-checked, so
  -- they cannot silently drift), then rewrite with the simplicial transport
  -- computation lemma.
  have h1 : (b.toCosimplicialAugmented).hom =
      (Functor.constComp _ _ _).inv ≫
        Functor.whiskerRight
          ((Data.Augmented.toSimplicialAugmented b.toAugmentedData).rightOp).hom
          (unopUnop (A ⥤ D)) := rfl
  -- Note: there is no `rightOp_hom` simp lemma; the projection is unfolded
  -- definitionally inside the `show` below instead.
  rw [h1, NatTrans.comp_app]
  change (𝟙 _) ≫ (unopUnop (A ⥤ D)).map
      ((NatTrans.rightOp
        (Data.Augmented.toSimplicialAugmented b.toAugmentedData).hom).app
        (SimplexCategory.mk n)) = _
  rw [Category.id_comp]
  change (unopUnop (A ⥤ D)).map
      (((Data.Augmented.toSimplicialAugmented b.toAugmentedData).hom.app
        (Opposite.op (SimplexCategory.mk n))).op) = _
  rw [Data.Augmented.toSimplicialAugmented_hom_app_mk, toAugmentedData_hom]
  -- The remaining goal is `(unopUnop _).map (X.op) = X.unop`: true
  -- definitionally (double `unop` cancels `op`), so `exact rfl` closes it.
  -- A plain `rw` with `unop_op` cannot be used here: after the semireducible
  -- `Data.Augmented` unfolding above, tactic matching no longer sees the
  -- pattern, while kernel defeq still goes through.
  exact rfl

/-- Coaugmentation component at an arbitrary simplex. -/
theorem toCosimplicialAugmented_hom_app (b : CobalancedCopairing G R L)
    (Δ : SimplexCategory) :
    (b.toCosimplicialAugmented).hom.app Δ =
      ((b.toDataHom).app Δ.len).unop := by
  obtain ⟨n⟩ := Δ
  exact toCosimplicialAugmented_hom_app_mk b n

/-- Degree zero reduces to the original copairing. -/
@[simp]
theorem toCosimplicialAugmented_hom_app_zero (b : CobalancedCopairing G R L) :
    (b.toCosimplicialAugmented).hom.app (SimplexCategory.mk 0) = b.copairing := by
  rw [toCosimplicialAugmented_hom_app_mk, toDataHom_app_zero]
  exact Quiver.Hom.unop_op _

/-- Genuine coaugmented map obtained from the degree-zero square. The point
map is `q` and the underlying map is `twoSidedCobarHom fR fL`; the comma
square follows from the opposite-data square after `unop`. -/
noncomputable def toCosimplicialAugmentedMap
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    b.toCosimplicialAugmented ⟶ b'.toCosimplicialAugmented where
  left := q
  right := twoSidedCobarHom fR fL
  w := by
    have e := toDataHom_unop_naturality b b' fR fL q hq
    -- Comma `w` is `F.map left ≫ Y.hom = X.hom ≫ G.map right`. Tactic matching
    -- (`rw`/`simp`) cannot see through the semireducible bundle layers here
    -- (the pattern is present but matching fails), so the Comma components are
    -- distributed by a kernel-checked `change`; the two `rw`s use lemmas stated
    -- exactly for the resulting terms, and the final `change` bridges the
    -- remaining functor-map unfolding by defeq.
    ext Δ x
    change (((CosimplicialObject.const (A ⥤ D)).map q).app Δ).app x ≫
          (((b'.toCosimplicialAugmented).hom).app Δ).app x =
        (((b.toCosimplicialAugmented).hom).app Δ).app x ≫
          (((𝟭 (CosimplicialObject (A ⥤ D))).map (twoSidedCobarHom fR fL)).app Δ).app x
    rw [toCosimplicialAugmented_hom_app, toCosimplicialAugmented_hom_app]
    -- `((const _).map q).app Δ` is `q`, and `((𝟭 _).map f).app Δ` is `f.app Δ`
    -- (definitional unfolding of the constant/identity functors, composed with
    -- `twoSidedCobarHom_app`, itself `rfl`); tactic matching cannot see through
    -- these layers, so the reduction is done by a kernel-checked `change`.
    change q.app x ≫ ((b'.toDataHom).app Δ.len).unop.app x =
      ((b.toDataHom).app Δ.len).unop.app x ≫ (cobarMap fR fL Δ.len).app x
    exact congrArg (fun t => t.app x) (e Δ.len)

/-- Left component of the genuine coaugmented map is the source morphism `q`,
covariant in `q`. -/
@[simp]
theorem toCosimplicialAugmentedMap_left
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    (toCosimplicialAugmentedMap b b' fR fL q hq).left = q :=
  rfl

/-- Right component of the genuine coaugmented map is `twoSidedCobarHom fR fL`,
covariant in both comodule morphisms. -/
@[simp]
theorem toCosimplicialAugmentedMap_right
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing) :
    (toCosimplicialAugmentedMap b b' fR fL q hq).right =
      twoSidedCobarHom fR fL :=
  rfl

/-- Component of the genuine right map at `SimplexCategory.mk n` is `cobarMap fR fL n`. -/
@[simp]
theorem toCosimplicialAugmentedMap_right_app_mk
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (n : ℕ) :
    (toCosimplicialAugmentedMap b b' fR fL q hq).right.app
        (SimplexCategory.mk n) =
      cobarMap fR fL n :=
  rfl

/-- Component of the genuine right map at an arbitrary simplex `Δ` is
`cobarMap fR fL Δ.len`; the `mk` form is the special case. No extra naturality is claimed here. -/
theorem toCosimplicialAugmentedMap_right_app
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (q : b.source ⟶ b'.source)
    (hq : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (Δ : SimplexCategory) :
    (toCosimplicialAugmentedMap b b' fR fL q hq).right.app Δ =
      cobarMap fR fL Δ.len := by
  obtain ⟨Δ⟩ := Δ
  rfl

/-- Identity law for genuine coaugmented maps: identity comodule morphisms and
the identity source map induce the identity coaugmented map, via the canonical
degree-zero square from `cobarMap_id`. -/
theorem toCosimplicialAugmentedMap_id
    (b : CobalancedCopairing G R L) :
    toCosimplicialAugmentedMap b b (𝟙 R) (𝟙 L) (𝟙 b.source)
      (by rw [cobarMap_id, Category.comp_id, Category.id_comp]) =
      𝟙 b.toCosimplicialAugmented := by
  apply CosimplicialObject.Augmented.hom_ext
  · rfl
  · change twoSidedCobarHom (𝟙 R) (𝟙 L) = 𝟙 (twoSidedCobar G R L)
    exact twoSidedCobarHom_id R L

/-- Composition law for genuine coaugmented maps over genuinely distinct
`R/R'/R''`, `L/L'/L''`, and source endpoints, via the canonical composed
degree-zero square `toAugmentedDataMap_comp_hq`. Proved by comma extensionality
with `twoSidedCobarHom_comp`; no componentwise simplex argument. -/
theorem toCosimplicialAugmentedMap_comp
    (b : CobalancedCopairing G R L) (b' : CobalancedCopairing G R' L')
    (b'' : CobalancedCopairing G R'' L'')
    (fR : R ⟶ R') (fL : L ⟶ L')
    (gR : R' ⟶ R'') (gL : L' ⟶ L'')
    (q : b.source ⟶ b'.source) (r : b'.source ⟶ b''.source)
    (hq1 : b.copairing ≫ cobarMap fR fL 0 = q ≫ b'.copairing)
    (hq2 : b'.copairing ≫ cobarMap gR gL 0 = r ≫ b''.copairing) :
    toCosimplicialAugmentedMap b b' fR fL q hq1 ≫
        toCosimplicialAugmentedMap b' b'' gR gL r hq2 =
      toCosimplicialAugmentedMap b b'' (fR ≫ gR) (fL ≫ gL) (q ≫ r)
        (toAugmentedDataMap_comp_hq b b' b'' fR fL gR gL q r hq1 hq2) := by
  apply CosimplicialObject.Augmented.hom_ext
  · rfl
  · change twoSidedCobarHom fR fL ≫ twoSidedCobarHom gR gL =
      twoSidedCobarHom (fR ≫ gR) (fL ≫ gL)
    exact twoSidedCobarHom_comp fR gR fL gL

end CobalancedCopairing

end Comonad
end CategoryTheory
