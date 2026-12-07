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

import MathlibExt.CategoryTheory.StrictThreeCategory.Transport

/-!
# Strict-three transport bridge tests

Generic clients exercise one-layer, two-layer, equality-induced, and combined transport forms.
-/

namespace CategoryTheory.StrictThreeCategory.TransportTests

universe u v w x

variable (C : StrictThreeCategory.{u, v, w, x})

example {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') (α : C.Two f g) :
    HEq α (C.castTwo hf hg α) :=
  C.castTwo_heq hf hg α

example {a b : C.Obj} {f g : C.One a b}
    {α α' β β' : C.Two f g} (hα : α = α') (hβ : β = β')
    (Γ : C.Three α β) :
    C.castThree hα hβ Γ = eqToHom hα.symm ≫ Γ ≫ eqToHom hβ :=
  C.castThree_eqToHom hα hβ Γ

example {a b : C.Obj} {f g : C.One a b}
    {α β γ : C.Two f g} (Γ : C.Three α β) (h : β = γ) :
    Γ ≫ eqToHom h = C.castThree rfl h Γ :=
  C.comp_eqToHom_castThree Γ h

example {a b : C.Obj} {f g : C.One a b}
    {α β γ : C.Two f g} (h : α = β) (Γ : C.Three β γ) :
    eqToHom h ≫ Γ = C.castThree h.symm rfl Γ :=
  C.eqToHom_comp_castThree h Γ

example {a b : C.Obj} {f g h : C.One a b}
    {α₁ β₁ : C.Two f g} {α₂ β₂ : C.Two g h}
    (k₁ : α₁ = β₁) (k₂ : α₂ = β₂) :
    C.compThreeOne (eqToHom k₁) (eqToHom k₂) =
      eqToHom (congrArg₂ (fun p q => C.compTwoOne p q) k₁ k₂) :=
  C.compThreeOne_eqToHom k₁ k₂

example {a b c : C.Obj}
    {f f' : C.One a b} {g g' : C.One b c}
    {α α' : C.Two f f'} {β β' : C.Two g g'}
    (h₁ : α = α') (h₂ : β = β') :
    C.compThreeZero (eqToHom h₁) (eqToHom h₂) =
      eqToHom (congrArg₂ (fun p q => C.compTwoZero p q) h₁ h₂) :=
  C.compThreeZero_eqToHom h₁ h₂

example {a b : C.Obj} {f g : C.One a b}
    {α β α' β' : C.Two f g} {Γ : C.Three α β} {Δ : C.Three α' β'}
    {hs : α = α'} {ht : β = β'} (h : C.castThree hs ht Γ = Δ) :
    Γ ≫ eqToHom ht = eqToHom hs ≫ Δ :=
  C.eqToHom_naturality_of_castThree h

example {a b : C.Obj} {f g : C.One a b}
    {α β α' β' μ ν : C.Two f g}
    (hsA : α = μ) (htA : β = ν) (hsB : α' = μ) (htB : β' = ν)
    (A : C.Three α β) (B : C.Three α' β') (M : C.Three μ ν)
    (hA : C.castThree hsA htA A = M)
    (hB : C.castThree hsB htB B = M) :
    C.castThree (hsA.trans hsB.symm) (htA.trans htB.symm) A = B :=
  C.castThree_compare_of_common_target hsA htA hsB htB A B M hA hB

example {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') (α : C.Two f g) (β : C.Two f' g') :
    letI := homBicategoryStrict C a b
    C.castTwo hf hg α = β ↔ α = eqToHom hf ≫ β ≫ eqToHom hg.symm :=
  C.castTwo_eq_iff_eqToHom_conj hf hg α β

example {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') {α β : C.Two f g} (Γ : C.Three α β) :
    letI := homBicategoryStrict C a b
    HEq (C.castThreeOver hf hg Γ)
      (C.compThreeOne
        (C.compThreeOne (C.idThree (eqToHom hf.symm)) Γ)
        (C.idThree (eqToHom hg))) :=
  C.castThreeOver_eqToHom_conj hf hg Γ

example {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') {α β : C.Two f g} (Γ : C.Three α β) :
    letI := homBicategoryStrict C a b
    C.castThree (C.eqToHom_conj_eq_castTwo hf hg α)
        (C.eqToHom_conj_eq_castTwo hf hg β)
        (C.compThreeOne
          (C.compThreeOne (C.idThree (eqToHom hf.symm)) Γ)
          (C.idThree (eqToHom hg))) =
      C.castThreeOver hf hg Γ :=
  C.castThreeOver_eq_castThree_eqToHom_conj hf hg Γ

example {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') {α β : C.Two f g} {α' β' : C.Two f' g'}
    (hα : C.castTwo hf hg α = α') (hβ : C.castTwo hf hg β = β')
    (Γ : C.Three α β) (Δ : C.Three α' β')
    (h : C.castThree hα hβ (C.castThreeOver hf hg Γ) = Δ) :
    letI := homBicategoryStrict C a b
    let srcEq := (C.eqToHom_conj_eq_castTwo hf hg α).trans hα
    let tgtEq := (C.eqToHom_conj_eq_castTwo hf hg β).trans hβ
    eqToHom srcEq.symm ≫
        C.compThreeOne
          (C.compThreeOne (C.idThree (eqToHom hf.symm)) Γ)
          (C.idThree (eqToHom hg)) ≫
      eqToHom tgtEq = Δ :=
  C.castThree_castThreeOver_eqToHom_conj hf hg hα hβ Γ Δ h

example {a b : C.Obj} {f f' g g' : C.One a b}
    (hf : f = f') (hg : g = g') {α β : C.Two f g} {α' β' : C.Two f' g'}
    (hα : C.castTwo hf hg α = α') (hβ : C.castTwo hf hg β = β')
    (Γ : C.Three α β) (Δ : C.Three α' β')
    (h : C.castThree hα hβ (C.castThreeOver hf hg Γ) = Δ) :
    letI := homBicategoryStrict C a b
    let backSrc := C.compTwoOne
      (C.compTwoOne (eqToHom hf) α') (eqToHom hg.symm)
    let backTgt := C.compTwoOne
      (C.compTwoOne (eqToHom hf) β') (eqToHom hg.symm)
    let backSrcEq : backSrc = α :=
      (congrArg (fun X => C.compTwoOne
        (C.compTwoOne (eqToHom hf) X) (eqToHom hg.symm)) hα.symm).trans
        (C.eqToHom_castTwo_conj_eq hf hg α)
    let backTgtEq : backTgt = β :=
      (congrArg (fun X => C.compTwoOne
        (C.compTwoOne (eqToHom hf) X) (eqToHom hg.symm)) hβ.symm).trans
        (C.eqToHom_castTwo_conj_eq hf hg β)
    eqToHom backSrcEq.symm ≫
        C.compThreeOne
          (C.compThreeOne (C.idThree (eqToHom hf)) Δ)
          (C.idThree (eqToHom hg.symm)) ≫
      eqToHom backTgtEq = Γ :=
  C.castThree_castThreeOver_eqToHom_conj_inv hf hg hα hβ Γ Δ h

end CategoryTheory.StrictThreeCategory.TransportTests
