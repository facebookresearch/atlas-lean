/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.PostnikovFiveTermCoefficientNaturality
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeRightDerivedPostnikovSingleUnit
public import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# An integral coefficient on the ordinary second page

Multiplication by two on the identity coefficient acts on the original
\((0,0)\) Postnikov term of a single \(\mathbb Z/3\)-module. The
ordinary second-page reader decodes its action as multiplication by two,
and the original first-row edge retains the same coefficient square.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace PostnikovOrdinaryEdgeIntegerTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ (ZMod 3)
local instance : HasDerivedCategory.{1} C := HasDerivedCategory.standard C
private abbrev G : C ⥤ C := 𝟭 C
private abbrev τ : G ⟶ G := (2 : ℕ) • 𝟙 G
private abbrev X : DerivedCategory.Plus C := (DerivedCategory.Plus.singleFunctor C 0).obj A
private abbrev M : C := (DerivedCategory.Plus.homologyFunctor C 0).obj X
private abbrev P : C := ((G.nativeRightDerivedPostnikovSpectralSequence X).page 2).X (0, 0)
private abbrev e : P ≅ M :=
  G.nativeRightDerivedPostnikovOrdinaryE2Iso X 0 0 ≪≫ G.rightDerivedZeroIsoSelf.app M
private abbrev m : P ⟶ P :=
  ((Functor.nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X).hom 2 (by decide)).f
    (0, 0)

/-- **Ordinary degree-zero coefficient double.** Native derivation
of \(2\operatorname{id}_G\) gives the same double identity on
\(R^0G\).

Source: derived here. -/
private theorem ordinary_double : τ.rightDerived 0 = (2 : ℕ) • 𝟙 (G.rightDerived 0) := by
  have hd : τ.rightDerivedFunctorPlus = (2 : ℕ) • 𝟙 G.rightDerivedFunctorPlus := by
    simp only [τ, two_nsmul, NatTrans.rightDerivedFunctorPlus_add,
      NatTrans.rightDerivedFunctorPlus_id]
  apply NatTrans.ext
  intro N
  apply (cancel_epi ((G.rightDerivedFunctorPlusSingleIso 0).hom.app N)).mp
  have h := Functor.rightDerivedFunctorPlusSingleIso_coefficient_naturality τ 0 N
  rw [hd] at h
  simpa only [NatTrans.nsmul_app, NatTrans.id_app, Functor.map_nsmul, Functor.map_id,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id] using h.symm

/-- **The original second-page reader decodes the coefficient.** The
constructed second-page coefficient map is multiplication by two under
the original ordinary reader and its degree-zero comparison.

Source: derived here. -/
private theorem decoded_page_map : m ≫ e.hom = e.hom ≫ ((2 : ℕ) • 𝟙 M) := by
  have h := Functor.nativeRightDerivedPostnikovOrdinaryE2Iso_coefficient_naturality τ X 0 0
  have ht := congrArg (fun f => f ≫ (G.rightDerivedZeroIsoSelf.app M).hom) h
  rw [ordinary_double] at ht
  simpa only [NatTrans.nsmul_app, NatTrans.id_app, Iso.trans_hom, Category.assoc,
    Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id] using ht

/-- **The original coefficient on the second page.** The native
second-page coefficient is the double identity, because the ordinary
reader is an isomorphism and retains that same coefficient action.

Source: derived here. -/
private theorem page_map_double : m = (2 : ℕ) • 𝟙 P := by
  apply (cancel_mono e.hom).mp
  simpa only [Preadditive.nsmul_comp, Preadditive.comp_nsmul,
    Category.id_comp, Category.comp_id] using decoded_page_map

private abbrev eClass : P ≅ A :=
  (G.nativeRightDerivedPostnikovInfinityPageIso X 0 0 0 (by decide) (by decide)).symm ≪≫
    G.nativeRightDerivedPostnikovSingleInfinityIso A
private def z : P := eClass.inv (1 : ZMod 3)

/-- **A decoded original second-page class.** The same native
infinity/singleton comparisons send the constructed second-page class
to one modulo three.

Source: derived here. -/
private theorem decode_class : eClass.hom z = (1 : ZMod 3) := by
  have h := ConcreteCategory.congr_hom eClass.inv_hom_id (1 : ZMod 3)
  simpa only [z, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using h

/-- **Nontrivial coefficient action on the original second page.**
The coefficient map decoded by the ordinary reader sends the same
class to two modulo three.

Source: derived here. -/
private theorem decode_page_image : eClass.hom (m z) = (2 : ZMod 3) := by
  rw [page_map_double]
  change eClass.hom ((2 : ℕ) • z) = (2 : ZMod 3)
  rw [eClass.hom.hom.toAddMonoidHom.map_nsmul z 2, decode_class]
  norm_num

example : z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => eClass.hom x) hz
  rw [decode_class, map_zero] at h
  norm_num at h

example : m z ≠ 0 := by
  intro hz
  have h := congrArg (fun x => eClass.hom x) hz
  rw [decode_page_image, map_zero] at h
  norm_num at h

example : m z ≠ z := by
  intro hz
  have h := congrArg (fun x => eClass.hom x) hz
  rw [decode_page_image, decode_class] at h
  norm_num at h

/-- **The original first-row edge coefficient square.** The
infinity coefficient of the singleton and the ordinary degree-zero
coefficient commute with its actual first supported-row abutment edge.

Source: derived here. -/
example :
    SpectralSequence.nativeInfinityMap
        (Functor.nativeRightDerivedPostnikovCoefficientSpectralSequenceMap τ X) (0, 0) ≫
        G.nativeRightDerivedPostnikovFirstRowEdge X 0 0 (by decide) =
      G.nativeRightDerivedPostnikovFirstRowEdge X 0 0 (by decide) ≫
        (DerivedCategory.Plus.homologyFunctor C 0).map (τ.rightDerivedFunctorPlus.app X) := by
  simpa only [zero_add] using
    Functor.nativeRightDerivedPostnikovFirstRowEdge_coefficient_naturality τ X 0 0 (by decide)

end PostnikovOrdinaryEdgeIntegerTests
