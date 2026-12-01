/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-! # Tests of the actual Ind tensor source -/

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open MathlibExt.AlgebraicGeometry.CompactSupportIndSheaves
open MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
open WantedExt.AlgebraicGeometry.IndSheafDerivedSourceRequests

-- At a pair of representables the pair of identities is terminal. Its cocone computes
-- the value of the tensor generator there without invoking the global Kan extension.
example (k : Type) [Field k] (X : TopCat.{0})
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) :
    ∀ P, ∃ c : Cocone (CostructuredArrow.proj (Ind.yoneda.prod Ind.yoneda)
      ((Ind.yoneda.prod Ind.yoneda).obj P) ⋙ tensorGenerators k X S),
      c.pt = (tensorGenerators k X S).obj P ∧ Nonempty (IsColimit c) := by
  intro P
  let t₁ := CostructuredArrow.mk (S := Ind.yoneda) (Y := P.1) (𝟙 (Ind.yoneda.obj P.1))
  let t₂ := CostructuredArrow.mk (S := Ind.yoneda) (Y := P.2) (𝟙 (Ind.yoneda.obj P.2))
  let h₁ : IsTerminal t₁ := CostructuredArrow.mkIdTerminal
  let h₂ : IsTerminal t₂ := CostructuredArrow.mkIdTerminal
  let ht : IsTerminal (t₁, t₂) := IsTerminal.ofUniqueHom
    (fun Q => (h₁.from Q.1, h₂.from Q.2))
    (fun _ g => Prod.ext (h₁.hom_ext g.1 _) (h₂.hom_ext g.2 _))
  let e := CostructuredArrow.prodEquivalence Ind.yoneda Ind.yoneda
    (Ind.yoneda.obj P.1) (Ind.yoneda.obj P.2)
  let ht' := IsTerminal.isTerminalObj e.inverse (t₁, t₂) ht
  exact ⟨coconeOfDiagramTerminal ht' _, rfl, ⟨colimitOfDiagramTerminal ht' _⟩⟩

example (k : Type) [Field k] (X : TopCat.{0}) [CompactSheafSource k X]
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)]
    (S : CompactTensorSource k X) :
    (compactYonedaPair k X).HasLeftKanExtension (tensorGenerators k X S) :=
  (actual_ind_tensor_source k X S).hasKan
