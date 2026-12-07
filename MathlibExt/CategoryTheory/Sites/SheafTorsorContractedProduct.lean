/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Sites.PresheafPseudoTorsor
public import MathlibExt.CategoryTheory.Sites.SheafTorsorClass

/-!
# The contracted product of a sheaf torsor and change of group

Let `f : M ⟶ M'` be a morphism of sheaves of `R`-modules on a site and `P` an `M`-torsor
(`CategoryTheory.SheafTorsor`). The contracted product `P ×^M M'` is the sheafification of the
presheaf `U ↦ (P(U) × M'(U)) / ∼`, where `(p · m, m') ∼ (p, f(m) + m')`, on which `M'` acts by
`[p, m'] · n = [p, m' + n]`; the presheaf is a locally nonempty pseudo-torsor
(`CategoryTheory.PresheafPseudoTorsor`), so its sheafification is an `M'`-torsor.

* `CategoryTheory.SheafTorsor.contractedProduct`: the `M'`-torsor `P ×^M M'`;
* `CategoryTheory.SheafTorsor.toContractedProduct`: the map `p ↦ [p, 0]`, which satisfies
  `[p · m, 0] = [p, 0] · f(m)` (`CategoryTheory.SheafTorsor.toContractedProduct_act`);
* `CategoryTheory.SheafTorsor.torsorClass_contractedProduct`: **change of group**,
  `[P ×^M M'] = f_* [P]` in `Ext¹(R, M')`, from the naturality of torsor classes
  (`CategoryTheory.SheafTorsor.torsorClass_comp_mk₀`).
-/

@[expose] public section

universe t v u

namespace CategoryTheory

open Opposite Limits

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type (max u v)} [Ring R]

namespace SheafTorsor

variable {M M' : Sheaf J (ModuleCat.{max u v} R)} (T : SheafTorsor M) (f : M ⟶ M')

/-- The relation on `P(U) × M'(U)` whose classes are the sections of the presheaf contracted
product: `(p, f(m) + m') ∼ (p · m, m')`, that is, the orbits of the action of `M(U)` by
`(p, m') ↦ (p · m, m' - f(m))`. -/
def contractedSetoid (U : Cᵒᵖ) : Setoid (T.P.obj.obj U × M'.obj.obj U) where
  r x y := ∃ m : M.obj.obj U, y.1 = T.act U x.1 m ∧ x.2 = (f.hom.app U).hom m + y.2
  iseqv :=
    { refl x := ⟨0, (T.act_zero U x.1).symm, by simp⟩
      symm := by
        rintro x y ⟨m, h₁, h₂⟩
        refine ⟨-m, ?_, ?_⟩
        · rw [h₁, ← T.act_add, add_neg_cancel, T.act_zero]
        · rw [h₂, map_neg, neg_add_cancel_left]
      trans := by
        rintro x y z ⟨m, h₁, h₂⟩ ⟨m', h₁', h₂'⟩
        refine ⟨m + m', ?_, ?_⟩
        · rw [h₁', h₁, T.act_add]
        · rw [h₂, h₂', map_add, add_assoc] }

/-- The **presheaf contracted product** of an `M`-torsor `P` along `f : M ⟶ M'`: the presheaf
`U ↦ (P(U) × M'(U)) / ∼`, with `(p · m, m') ∼ (p, f(m) + m')` (`contractedSetoid`), on which `M'`
acts by `[p, m'] · n = [p, m' + n]`. It is a locally nonempty pseudo-torsor under `M'`. -/
def contractedProductPresheaf : PresheafPseudoTorsor M' where
  Q :=
    { obj U := _root_.Quotient (T.contractedSetoid f U)
      map {U V} g := ↾_root_.Quotient.map
        (fun x ↦ (T.P.obj.map g x.1, (M'.obj.map g).hom x.2)) (by
          rintro x y ⟨m, h₁, h₂⟩
          refine ⟨(M.obj.map g).hom m, ?_, ?_⟩
          · change T.P.obj.map g y.1 = _
            rw [h₁, T.act_map]
          · change (M'.obj.map g).hom x.2 = _ + (M'.obj.map g).hom y.2
            rw [h₂, map_add]
            congr 1
            exact (NatTrans.naturality_apply f.hom g m).symm)
      map_id U := by
        ext x
        induction x using _root_.Quotient.inductionOn
        simp
      map_comp g g' := by
        ext x
        induction x using _root_.Quotient.inductionOn
        simp }
  act U x n := _root_.Quotient.map (fun y ↦ (y.1, y.2 + n)) (by
    rintro y z ⟨m, h₁, h₂⟩
    exact ⟨m, h₁, by change y.2 + n = _ + (z.2 + n); rw [h₂, add_assoc]⟩) x
  act_zero U x := by
    induction x using _root_.Quotient.inductionOn
    simp
  act_add U x m m' := by
    induction x using _root_.Quotient.inductionOn
    simp [add_assoc]
  act_map g x m := by
    induction x using _root_.Quotient.inductionOn
    simp
  bijective U x := by
    induction x using _root_.Quotient.inductionOn with
    | h x =>
      obtain ⟨p, a⟩ := x
      refine ⟨fun n n' h ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨m, h₁, h₂⟩ := _root_.Quotient.exact (s := T.contractedSetoid f U) h
        have hm : m = 0 :=
          (T.bijective U p).injective (by rw [T.act_zero]; exact h₁.symm)
        rw [hm, map_zero, zero_add] at h₂
        exact add_left_cancel h₂
      · induction y using _root_.Quotient.inductionOn with
        | h y =>
          obtain ⟨q, b⟩ := y
          obtain ⟨m, hm⟩ := (T.bijective U p).surjective q
          refine ⟨(f.hom.app U).hom m + b - a,
            _root_.Quotient.sound (s := T.contractedSetoid f U) ⟨m, hm.symm, ?_⟩⟩
          change a + ((f.hom.app U).hom m + b - a) = (f.hom.app U).hom m + b
          abel
  locallyNonempty X := by
    refine J.superset_covering ?_ (T.locallyNonempty X)
    rintro Y g ⟨p⟩
    exact ⟨_root_.Quotient.mk (T.contractedSetoid f (op Y)) (p, 0)⟩

variable [J.HasSheafCompose (forget (ModuleCat.{max u v} R))]

/-- The **contracted product** `P ×^M M'` of an `M`-torsor `P` along a morphism `f : M ⟶ M'` of
sheaves of `R`-modules: the sheafification of the presheaf `U ↦ (P(U) × M'(U)) / ∼`, with
`(p · m, m') ∼ (p, f(m) + m')`, on which `M'` acts by `[p, m'] · n = [p, m' + n]`. It is an
`M'`-torsor (`contractedProductPresheaf`, `PresheafPseudoTorsor.sheafify`). -/
noncomputable def contractedProduct : SheafTorsor M' :=
  (T.contractedProductPresheaf f).sheafify

/-- The map of presheaves of sets `p ↦ [p, 0]` from `P` to the presheaf contracted product. -/
def toContractedProductPresheaf : T.P.obj ⟶ (T.contractedProductPresheaf f).Q where
  app U := ↾fun p ↦ _root_.Quotient.mk (T.contractedSetoid f U) (p, 0)
  naturality U V g := by
    ext p
    change _root_.Quotient.mk _ (T.P.obj.map g p, 0) =
      _root_.Quotient.mk _ (T.P.obj.map g p, (M'.obj.map g).hom 0)
    rw [map_zero]

/-- The map `P ⟶ P ×^M M'`, `p ↦ [p, 0]`. It is equivariant along `f`
(`toContractedProduct_act`). -/
noncomputable def toContractedProduct : T.P ⟶ (T.contractedProduct f).P :=
  ObjectProperty.homMk
    (T.toContractedProductPresheaf f ≫ (T.contractedProductPresheaf f).toSheafify)

/-- The map `p ↦ [p, 0]` from `P` to `P ×^M M'` is equivariant along `f`:
`[p · m, 0] = [p, 0] · f(m)`. -/
theorem toContractedProduct_act (U : Cᵒᵖ) (p : T.P.obj.obj U) (m : M.obj.obj U) :
    (T.toContractedProduct f).hom.app U (T.act U p m) =
      (T.contractedProduct f).act U ((T.toContractedProduct f).hom.app U p)
        ((f.hom.app U).hom m) := by
  have hq : (T.contractedProductPresheaf f).act U
      (show (T.contractedProductPresheaf f).Q.obj U from _root_.Quotient.mk _ (p, 0))
        ((f.hom.app U).hom m) =
      (show (T.contractedProductPresheaf f).Q.obj U from
        _root_.Quotient.mk _ (T.act U p m, 0)) :=
    _root_.Quotient.sound (s := T.contractedSetoid f U) ⟨m, rfl, by
      change 0 + _ = _ + 0
      rw [zero_add, add_zero]⟩
  change (T.contractedProductPresheaf f).toSheafify.app U
      (show (T.contractedProductPresheaf f).Q.obj U from
        _root_.Quotient.mk _ (T.act U p m, 0)) =
    (T.contractedProductPresheaf f).sheafify.act U
      ((T.contractedProductPresheaf f).toSheafify.app U
        (show (T.contractedProductPresheaf f).Q.obj U from _root_.Quotient.mk _ (p, 0))) _
  rw [← hq, PresheafPseudoTorsor.toSheafify_act]

variable [HasSheafify J (ModuleCat.{max u v} R)]
  [J.PreservesSheafification (forget (ModuleCat.{max u v} R))]
  [HasExt.{t} (Sheaf J (ModuleCat.{max u v} R))]

/-- **Change of group for torsor classes.** For a morphism `f : M ⟶ M'` of sheaves of `R`-modules
and an `M`-torsor `P`, the class of the contracted product `P ×^M M'` in `Ext¹(R, M')` is
`f_* [P]`, the composition of the class of `P` with `f`. -/
theorem torsorClass_contractedProduct :
    (T.contractedProduct f).torsorClass = T.torsorClass.comp (Abelian.Ext.mk₀ f) (zero_add 1) :=
  (torsorClass_comp_mk₀ f (T.toContractedProduct f) (T.toContractedProduct_act f)).symm

end SheafTorsor

end CategoryTheory
