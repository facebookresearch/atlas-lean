/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Data.ZMod.Basic
import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovTransgressionCoefficientMaps
import Mathlib.Tactic

/-!
# An integral coefficient map on the original Postnikov interval

The coefficient transformation \(2\operatorname{id}\) on integral modules
acts on the original singleton Postnikov full interval of \(\mathbb Z/3\).
The native singleton reader decodes a nonzero class and its image to one
and two modulo three. Thus the constructed coefficient map is nonzero,
changes that class, and retains the actual full-interval unit comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace PostnikovCoefficientIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ (ZMod 3)
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
private abbrev G : C ⥤ C := 𝟭 C
private abbrev τ : G ⟶ G := (2 : ℕ) • 𝟙 G
private abbrev X : DerivedCategory.Plus C := (DerivedCategory.Plus.singleFunctor C 0).obj A
private abbrev V : C :=
  (DerivedCategory.Plus.homologyFunctor C 0).obj (G.rightDerivedFunctorPlus.obj X)
private abbrev e : V ≅ A :=
  (G.rightDerivedFunctorPlusSingleIso 0).app A ≪≫ G.rightDerivedZeroIsoSelf.app A
private def z : V := e.inv (1 : ZMod 3)
private abbrev m : V ⟶ V :=
  (DerivedCategory.Plus.homologyFunctor C 0).map (τ.rightDerivedFunctorPlus.app X)

/-- **Native coefficient double.** The derived coefficient map of
\(2\operatorname{id}_G\) is the same double identity on \(R^+G\).

Source: derived here. -/
private theorem derived_double :
    τ.rightDerivedFunctorPlus = (2 : ℕ) • 𝟙 G.rightDerivedFunctorPlus := by
  simp only [τ, two_nsmul, NatTrans.rightDerivedFunctorPlus_add,
    NatTrans.rightDerivedFunctorPlus_id]

/-- **The ordinary target double.** Degree-zero homology of the same
native coefficient map is \(2\operatorname{id}_V\).

Source: derived here. -/
private theorem m_eq_double : m = (2 : ℕ) • 𝟙 V := by
  dsimp only [m]
  rw [derived_double]
  simp only [NatTrans.nsmul_app, NatTrans.id_app, Functor.map_nsmul, Functor.map_id]

/-- **Decoded original class.** The native singleton comparison sends
the constructed class to one modulo three.

Source: derived here. -/
private theorem decode : e.hom z = (1 : ZMod 3) := by
  have h := ConcreteCategory.congr_hom e.inv_hom_id (1 : ZMod 3)
  simpa only [z, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- **Decoded coefficient image.** The actual coefficient map sends
the same class to two modulo three under its native reader.

Source: derived here. -/
private theorem decode_image : e.hom (m z) = (2 : ZMod 3) := by
  rw [m_eq_double]
  change e.hom ((2 : ℕ) • z) = (2 : ZMod 3)
  have hlin : e.hom ((2 : ℕ) • z) = (2 : ℕ) • e.hom z :=
    e.hom.hom.toAddMonoidHom.map_nsmul z 2
  rw [hlin, decode]
  norm_num

example : z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  rw [decode, map_zero] at h
  norm_num at h

example : m z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  rw [decode_image, map_zero] at h
  norm_num at h

example : m z ≠ z := by
  intro hz
  have h := congrArg (fun x => e.hom x) hz
  rw [decode_image, decode] at h
  norm_num at h

example : m ≠ 0 := by
  intro hm
  have h := decode_image
  rw [hm] at h
  simp only [ConcreteCategory.zero_apply, map_zero] at h
  norm_num at h

/-- **Original full-interval coefficient square.** The constructed
Postnikov map uses the same native target double and full-interval reader.

Source: derived here. -/
example :
    ((Functor.nativeRightDerivedPostnikovCoefficientMap τ X).hom 0).app
        (ComposableArrows.mk₁ (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (Functor.nativeRightDerivedPostnikovFullIntervalIso G X 0).hom =
      (Functor.nativeRightDerivedPostnikovFullIntervalIso G X 0).hom ≫ m :=
  Functor.nativeRightDerivedPostnikovCoefficientMap_fullInterval τ X 0

end PostnikovCoefficientIntegerTests
