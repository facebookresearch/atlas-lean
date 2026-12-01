/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Languages.LambdaCalculus.FOmega.TypeNormalization
import Cslib.Foundations.Relation.Termination

/-! # Strong normalization of pure Fω type operators: tests

One concrete step for each of the seven rules; `(λX::*. X → X)` applied to a variable of kind `*`
and to a closed type, with their unique normal forms; a higher-kinded identity; normal types with
no step; conversion read off normal forms; the translation of arrows and universal types; and a
signature pin for every public declaration. -/

open Cslib.Languages.LambdaCalculus
open Cslib.Languages.LambdaCalculus.FOmega

/-- `X0`, the variable of kind `*` in the context `[*]`. -/
private def X0 : Ty [.star] .star := .var .zero

private def selfArrow {Δ : List Kind} : Ty Δ (.arrow .star .star) :=
  .lam (.arr (.var .zero) (.var .zero))

private def X0Arrow : Ty [.star] .star := .arr X0 X0

/-- `∀Y::*. Y → Y`, a closed type. -/
private def polyId : Ty [] .star := .all (.arr (.var .zero) (.var .zero))

/-- The identity on operators of kind `* ⇒ *`. -/
private def opId : Ty [.star] (.arrow (.arrow .star .star) (.arrow .star .star)) :=
  .lam (.var .zero)

private theorem var_normal {Δ : List Kind} {κ : Kind} (x : KVar Δ κ) :
    Relation.Normal Ty.Step (Ty.var x) := by
  rintro ⟨b, h⟩
  cases h

private theorem arr_normal {Δ : List Kind} {a b : Ty Δ .star} (ha : Relation.Normal Ty.Step a)
    (hb : Relation.Normal Ty.Step b) : Relation.Normal Ty.Step (Ty.arr a b) := by
  rintro ⟨c, h⟩
  cases h with
  | arrL h _ => exact ha ⟨_, h⟩
  | arrR _ h => exact hb ⟨_, h⟩

private theorem all_normal {Δ : List Kind} {κ : Kind} {b : Ty (κ :: Δ) .star}
    (hb : Relation.Normal Ty.Step b) : Relation.Normal Ty.Step (Ty.all b) := by
  rintro ⟨c, h⟩
  cases h with
  | all h => exact hb ⟨_, h⟩

private theorem baseArrow_normal : Relation.Normal Ty.Step X0Arrow :=
  arr_normal (var_normal _) (var_normal _)

/-! ## One step per rule -/

example : Ty.Step (.app selfArrow X0) X0Arrow := .beta _ _

example : Ty.Step (Δ := []) (κ := .arrow .star .star)
    (.lam (.app (.lam (.var .zero)) (.var .zero))) (.lam (.var .zero)) := .lam (.beta _ _)

example : Ty.Step (.app (.app opId selfArrow) X0) (.app selfArrow X0) :=
  .appL (.beta _ _) _

example : Ty.Step (Δ := [.arrow .star .star, .star])
    (.app (.var .zero) (.app (.lam (.var .zero)) (.var (.succ .zero))))
    (.app (.var .zero) (.var (.succ .zero))) := .appR _ (.beta _ _)

example : Ty.Step (.arr (.app (.lam (.var .zero)) X0) X0) X0Arrow := .arrL (.beta _ _) _

example : Ty.Step (.arr X0 (.app (.lam (.var .zero)) X0)) X0Arrow := .arrR _ (.beta _ _)

example : Ty.Step (Δ := []) (.all (κ := .star) (.app (.lam (.var .zero)) (.var .zero)))
    (.all (.var .zero)) := .all (.beta _ _)

/-! ## The card's test, repaired: a variable of kind `*`, a closed type, a higher-kinded identity -/

example : ∀ n, Ty.Steps (.app selfArrow X0) n ∧ Relation.Normal Ty.Step n → n = X0Arrow := by
  intro n hn
  obtain ⟨m, _, huniq⟩ := Ty.existsUnique_normalForm (.app selfArrow X0)
  rw [huniq n hn, ← huniq X0Arrow ⟨.single (.beta _ _), baseArrow_normal⟩]

example : ∀ n, Ty.Steps (.app selfArrow polyId) n ∧ Relation.Normal Ty.Step n →
    n = .arr polyId polyId := by
  intro n hn
  have hp : Relation.Normal Ty.Step polyId :=
    all_normal (arr_normal (var_normal _) (var_normal _))
  obtain ⟨m, _, huniq⟩ := Ty.existsUnique_normalForm (.app selfArrow polyId)
  rw [huniq n hn, ← huniq (.arr polyId polyId) ⟨.single (.beta _ _), arr_normal hp hp⟩]

example : Ty.Steps (.app (.app opId selfArrow) X0) X0Arrow :=
  .tail (.single (.appL (.beta _ _) _)) (.beta _ _)

example : ∀ n, Ty.Steps (.app (.app opId selfArrow) X0) n ∧ Relation.Normal Ty.Step n →
    n = X0Arrow := by
  intro n hn
  obtain ⟨m, _, huniq⟩ := Ty.existsUnique_normalForm (.app (.app opId selfArrow) X0)
  rw [huniq n hn,
    ← huniq X0Arrow ⟨.tail (.single (.appL (.beta _ _) _)) (.beta _ _), baseArrow_normal⟩]

/-! ## Normal types have no step -/

example : Relation.Normal Ty.Step X0Arrow := baseArrow_normal

example : Relation.Normal (Ty.Step (Δ := [.star]) (κ := .star))
    (.all (.arr (.var .zero) (.var (.succ .zero)))) :=
  all_normal (arr_normal (var_normal _) (var_normal _))

/-! ## Conversion read off normal forms -/

example : Ty.Conv (.app selfArrow X0) X0Arrow :=
  (Ty.conv_iff_normalForm (.single (.beta _ _)) baseArrow_normal).mpr .refl

example : ¬ Ty.Conv X0Arrow X0 := by
  intro h
  have hs : Ty.Steps X0 X0Arrow := (Ty.conv_iff_normalForm .refl baseArrow_normal).mp h
  have he : X0 = X0Arrow := Relation.Normal.reflTransGen_eq (var_normal _) hs
  cases he

/-! ## The translation of arrows and universal types -/

example : (Ty.arr (Δ := [.star, .star]) (.var .zero) (.var (.succ .zero))).toStlc =
    .app (.app Ty.arrConst (.var .zero)) (.var (.succ .zero)) := rfl

example : (Ty.all (Δ := []) (κ := .star) (.var .zero)).toStlc =
    .app (.lam (.var .zero)) (Kind.inhabitant .star) := rfl

/-! ## Signature pins for every public declaration -/

example : Kind → Stlc.Ty Unit := Kind.toStlc

example {Δ : List Kind} {κ : Kind} : KVar Δ κ → Stlc.Var (Δ.map Kind.toStlc) κ.toStlc :=
  KVar.toStlc

example (κ : Kind) {Γ : List (Stlc.Ty Unit)} : Stlc.Tm Γ κ.toStlc := Kind.inhabitant κ

example {Γ : List (Stlc.Ty Unit)} :
    Stlc.Tm Γ (.arr (Kind.toStlc .star) (.arr (Kind.toStlc .star) (Kind.toStlc .star))) :=
  Ty.arrConst

example {Δ : List Kind} {κ : Kind} : Ty Δ κ → Stlc.Tm (Δ.map Kind.toStlc) κ.toStlc := Ty.toStlc

example {Δ Ε : List Kind} (ρ : KRen Δ Ε) {A : Stlc.Ty Unit} :
    Stlc.Var (Δ.map Kind.toStlc) A → Stlc.Var (Ε.map Kind.toStlc) A := KRen.toStlc ρ

example {Δ Ε : List Kind} (σ : Ty.Sub Δ Ε) {A : Stlc.Ty Unit} :
    Stlc.Var (Δ.map Kind.toStlc) A → Stlc.Tm (Ε.map Kind.toStlc) A := Ty.Sub.toStlc σ

example {Δ : List Kind} {κ : Kind} : Ty Δ κ → Ty Δ κ → Prop := Ty.Step

example {Δ : List Kind} {κ : Kind} (a b : Ty Δ κ) :
    Ty.Steps a b = Relation.ReflTransGen Ty.Step a b := rfl

example {Δ Ε : List Kind} {κ : Kind} (ρ : KRen Δ Ε) (t : Ty Δ κ) :
    (t.rename ρ).toStlc = Stlc.Tm.rename (KRen.toStlc ρ) t.toStlc := Ty.toStlc_rename ρ t

example {Δ Ε : List Kind} {κ : Kind} (σ : Ty.Sub Δ Ε) (t : Ty Δ κ) :
    (t.subst σ).toStlc = Stlc.Tm.subst (Ty.Sub.toStlc σ) t.toStlc := Ty.toStlc_subst σ t

example {Δ : List Kind} {κ μ : Kind} (b : Ty (μ :: Δ) κ) (a : Ty Δ μ) :
    (b.instantiate a).toStlc = Stlc.Tm.instantiate b.toStlc a.toStlc :=
  Ty.toStlc_instantiate b a

example {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} (h : Ty.Step a b) :
    Stlc.FullBeta a.toStlc b.toStlc := h.toStlc

example {Δ : List Kind} {κ : Kind} (a : Ty Δ κ) : Relation.SN (Ty.Step (Δ := Δ) (κ := κ)) a :=
  Ty.stronglyNormalizing a

example {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} (h : Ty.Step a b) : Ty.Par a b := h.par

example {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} (h : Ty.Par a b) : Ty.Steps a b := h.steps

example {Δ : List Kind} {κ : Kind} {a b : Ty Δ κ} : Ty.Red a b ↔ Ty.Steps a b := Ty.red_iff_steps

example {Δ : List Kind} {κ : Kind} (a : Ty Δ κ) :
    ∃! n, Ty.Steps a n ∧ Relation.Normal (Ty.Step (Δ := Δ) (κ := κ)) n :=
  Ty.existsUnique_normalForm a

example {Δ : List Kind} {κ : Kind} {a b n : Ty Δ κ} (ha : Ty.Steps a n)
    (hn : Relation.Normal (Ty.Step (Δ := Δ) (κ := κ)) n) : Ty.Conv a b ↔ Ty.Steps b n :=
  Ty.conv_iff_normalForm ha hn
