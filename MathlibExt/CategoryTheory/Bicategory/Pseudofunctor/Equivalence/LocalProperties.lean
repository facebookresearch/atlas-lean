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

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence

/-!
# Local fullness and faithfulness under pseudofunctor equivalence

An actual adjoint equivalence of pseudofunctors transfers local fullness and
faithfulness in both directions. Its component adjoint equivalences make
precomposition and postcomposition faithful and full; its naturality gives
the conjugating natural isomorphism between the hom functors.

## Main statements

* `CategoryTheory.Pseudofunctor.isLocallyFaithful_of_equivalence`
* `CategoryTheory.Pseudofunctor.isLocallyFull_of_equivalence`
* `CategoryTheory.Pseudofunctor.isLocallyFaithful_iff_of_equivalence`
* `CategoryTheory.Pseudofunctor.isLocallyFull_iff_of_equivalence`
-/

@[expose] public section

namespace CategoryTheory

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB

/-- Equivalent pseudofunctors give the same equality relation on parallel 2-cell images. -/
theorem Pseudofunctor.map₂_eq_iff_of_equivalence
    {A : Type uA} [Bicategory.{wA, vA} A]
    {B : Type uB} [Bicategory.{wB, vB} B]
    {F G : A ⥤ᵖ B} (E : Bicategory.Equivalence F G)
    {a b : A} {f g : a ⟶ b} (Γ Δ : f ⟶ g) :
    F.map₂ Γ = F.map₂ Δ ↔ G.map₂ Γ = G.map₂ Δ := by
  let Fab := F.toPrelaxFunctor.mapFunctor a b
  let Gab := G.toPrelaxFunctor.mapFunctor a b
  let post := Bicategory.postcomp (F.obj a) (E.hom.app b)
  let pre := Bicategory.precomp (G.obj b) (E.hom.app a)
  let : post.IsEquivalence :=
    Bicategory.isEquivalence_postcomp (F.obj a) (Bicategory.Equivalence.appEquiv E b)
  let : pre.IsEquivalence :=
    Bicategory.isEquivalence_precomp (Bicategory.Equivalence.appEquiv E a) (G.obj b)
  let N : Fab ⋙ post ≅ Gab ⋙ pre := Pseudofunctor.StrongTrans.conjNatIso E.hom a b
  constructor
  · intro hF
    have hpre : (Gab ⋙ pre).map Γ = (Gab ⋙ pre).map Δ := by
      rw [← cancel_epi (N.hom.app f)]
      rw [← N.hom.naturality Γ, ← N.hom.naturality Δ]
      exact congrArg (fun z => post.map z ≫ N.hom.app g) hF
    exact pre.map_injective hpre
  · intro hG
    have hpost : (Fab ⋙ post).map Γ = (Fab ⋙ post).map Δ := by
      rw [← cancel_mono (N.hom.app g)]
      rw [N.hom.naturality Γ, N.hom.naturality Δ]
      exact congrArg (fun z => N.hom.app f ≫ pre.map z) hG
    exact post.map_injective hpost

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {F G : A ⥤ᵖ B}

/-- Local faithfulness transfers through an actual equivalence of
pseudofunctors. The chosen component equivalences supply faithful hom
whiskering, and their naturality supplies the hom-functor comparison. -/
theorem isLocallyFaithful_of_equivalence (e : Bicategory.Equivalence F G)
    (hF : F.IsLocallyFaithful) : G.IsLocallyFaithful := by
  intro a b
  let Fab := F.toPrelaxFunctor.mapFunctor a b
  let Gab := G.toPrelaxFunctor.mapFunctor a b
  let post := Bicategory.postcomp (F.obj a) (e.hom.app b)
  let pre := Bicategory.precomp (G.obj b) (e.hom.app a)
  let : Fab.Faithful := hF a b
  let : post.IsEquivalence :=
    Bicategory.isEquivalence_postcomp (F.obj a) (Bicategory.Equivalence.appEquiv e b)
  let : pre.IsEquivalence :=
    Bicategory.isEquivalence_precomp (Bicategory.Equivalence.appEquiv e a) (G.obj b)
  let : (Fab ⋙ post).Faithful := inferInstance
  let : (Gab ⋙ pre).Faithful :=
    Functor.Faithful.of_iso (StrongTrans.conjNatIso e.hom a b)
  exact Functor.Faithful.of_comp Gab pre

/-- Local fullness transfers through an actual equivalence of
pseudofunctors. Fullness of whiskering preserves preimages, and faithfulness
of whiskering cancels the recovered image equality. -/
theorem isLocallyFull_of_equivalence (e : Bicategory.Equivalence F G)
    (hF : F.IsLocallyFull) : G.IsLocallyFull := by
  intro a b
  let Fab := F.toPrelaxFunctor.mapFunctor a b
  let Gab := G.toPrelaxFunctor.mapFunctor a b
  let post := Bicategory.postcomp (F.obj a) (e.hom.app b)
  let pre := Bicategory.precomp (G.obj b) (e.hom.app a)
  let : Fab.Full := hF a b
  let : post.IsEquivalence :=
    Bicategory.isEquivalence_postcomp (F.obj a) (Bicategory.Equivalence.appEquiv e b)
  let : pre.IsEquivalence :=
    Bicategory.isEquivalence_precomp (Bicategory.Equivalence.appEquiv e a) (G.obj b)
  let : (Fab ⋙ post).Full := inferInstance
  let : (Gab ⋙ pre).Full :=
    Functor.Full.of_iso (StrongTrans.conjNatIso e.hom a b)
  exact Functor.Full.of_comp_faithful Gab pre

/-- Both directions use the same actual equivalence and its inverse. -/
theorem isLocallyFaithful_iff_of_equivalence (e : Bicategory.Equivalence F G) :
    F.IsLocallyFaithful ↔ G.IsLocallyFaithful :=
  ⟨isLocallyFaithful_of_equivalence e,
    isLocallyFaithful_of_equivalence (Bicategory.Equivalence.symm' e)⟩

/-- Local fullness is invariant under equivalence of pseudofunctors. -/
theorem isLocallyFull_iff_of_equivalence (e : Bicategory.Equivalence F G) :
    F.IsLocallyFull ↔ G.IsLocallyFull :=
  ⟨isLocallyFull_of_equivalence e,
    isLocallyFull_of_equivalence (Bicategory.Equivalence.symm' e)⟩

end Pseudofunctor

end CategoryTheory
