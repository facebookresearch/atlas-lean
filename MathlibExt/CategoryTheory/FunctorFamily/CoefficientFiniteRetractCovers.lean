/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.CoefficientFiniteConeProperties

/-!
# Coefficient properties from finite product and coproduct retract covers

Let \(H:C'\to C\) be a functor between arbitrary categories. A finite product
retract cover expresses every object of \(C\) as a retract of a limiting cone on
finitely many objects \(H(Y_j)\). The coproduct version uses a colimiting cocone.
The empty finite diagram is allowed in both definitions.

For a natural transformation \(\alpha:F\Rightarrow G\), suppose that both
coefficient functors preserve these finite diagrams. A morphism property stable
under the corresponding finite operation and under arrow retracts then holds
at every object of \(C\) exactly when it holds at every object \(H(Y)\). The
proof uses the original coefficient components and the actual retract maps.
All object and morphism universes of the three categories are independent.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uC' vC' uC vC uD vD

namespace CategoryTheory.Functor

variable {C' : Type uC'} [Category.{vC'} C']
  {C : Type uC} [Category.{vC} C]

/-- **Finite product retract cover.** Every object \(X\) of \(C\) is a retract
of the vertex of a limiting cone on a finite family \(H(Y_j)\), indexed by
\(j\in\{0,\ldots,n-1\}\). Both the limiting cone and the retract are actual data.
The case \(n=0\) includes retracts of terminal objects.

**Hypotheses.** \(H:C'\to C\) is a functor between arbitrary categories; no
products outside the exhibited diagrams are required.

Source: derived here. -/
def IsFiniteProductRetractCover (H : C' ⥤ C) : Prop :=
  ∀ X : C, ∃ (n : ℕ) (B : Fin n → C')
    (c : Cone (Discrete.functor (fun j => H.obj (B j)))),
    Nonempty (IsLimit c) ∧ Nonempty (Retract X c.pt)

/-- **Finite coproduct retract cover.** Every object \(X\) of \(C\) is a retract
of the vertex of a colimiting cocone on a finite family \(H(Y_j)\), indexed by
\(j\in\{0,\ldots,n-1\}\). The case \(n=0\) includes retracts of initial objects.
The colimiting cocone and its retract maps are retained.

**Hypotheses.** \(H:C'\to C\) is a functor between arbitrary categories; only
the displayed finite coproducts are required to exist.

Source: derived here. -/
def IsFiniteCoproductRetractCover (H : C' ⥤ C) : Prop :=
  ∀ X : C, ∃ (n : ℕ) (B : Fin n → C')
    (c : Cocone (Discrete.functor (fun j => H.obj (B j)))),
    Nonempty (IsColimit c) ∧ Nonempty (Retract X c.pt)

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {C' : Type uC'} [Category.{vC'} C']
  {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {F G : C ⥤ D}

/-- **Detection through finite products and retracts.** For a natural
transformation \(\alpha:F\Rightarrow G\), the property \(P\) holds for every
component \(\alpha_X\) if and only if it holds for every \(\alpha_{H(Y)}\).

**Hypotheses.** \(H:C'\to C\) is a finite product retract cover. The property
\(P\) is stable under finite products of arrows and under arrow retracts.
Both \(F,G:C\to D\) preserve the finite diagrams formed from objects \(H(Y)\).
The categories are arbitrary. In particular, product stability is the relevant
assumption for monomorphisms.

Source: derived here. -/
theorem property_app_iff_of_finiteProductRetractCover (P : MorphismProperty D)
    [P.IsStableUnderFiniteProducts] [P.IsStableUnderRetracts]
    (α : F ⟶ G) (H : C' ⥤ C) (hcover : H.IsFiniteProductRetractCover)
    [instF : ∀ (n : ℕ) (B : Fin n → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) F]
    [instG : ∀ (n : ℕ) (B : Fin n → C'),
      PreservesLimit (Discrete.functor (fun j => H.obj (B j))) G] :
    (∀ X : C, P (α.app X)) ↔ ∀ Y : C', P (α.app (H.obj Y)) := by
  constructor
  · intro h Y
    exact h (H.obj Y)
  · intro h X
    rcases hcover X with ⟨n, B, c, ⟨hc⟩, ⟨hX⟩⟩
    letI : PreservesLimit (Discrete.functor (fun j => H.obj (B j))) F := instF n B
    letI : PreservesLimit (Discrete.functor (fun j => H.obj (B j))) G := instG n B
    letI : P.IsStableUnderLimitsOfShape (Discrete (Fin n)) := by infer_instance
    refine property_app_of_retract_isLimit P α
      (Discrete.functor (fun j => H.obj (B j))) c hc hX ?_
    intro j
    exact h (B j.as)

/-- **Detection through finite coproducts and retracts.** A natural
transformation \(\alpha:F\Rightarrow G\) has property \(P\) at every object
of \(C\) if and only if it has \(P\) at every object \(H(Y)\).

**Hypotheses.** \(H:C'\to C\) is a finite coproduct retract cover, \(P\) is
stable under finite coproducts of arrows and under arrow retracts, and both
coefficient functors preserve the finite image diagrams. These are
hypotheses in arbitrary categories; coproduct stability applies to epimorphisms.

Source: derived here. -/
theorem property_app_iff_of_finiteCoproductRetractCover (P : MorphismProperty D)
    [P.IsStableUnderFiniteCoproducts] [P.IsStableUnderRetracts]
    (α : F ⟶ G) (H : C' ⥤ C) (hcover : H.IsFiniteCoproductRetractCover)
    [instF : ∀ (n : ℕ) (B : Fin n → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) F]
    [instG : ∀ (n : ℕ) (B : Fin n → C'),
      PreservesColimit (Discrete.functor (fun j => H.obj (B j))) G] :
    (∀ X : C, P (α.app X)) ↔ ∀ Y : C', P (α.app (H.obj Y)) := by
  constructor
  · intro h Y
    exact h (H.obj Y)
  · intro h X
    rcases hcover X with ⟨n, B, c, ⟨hc⟩, ⟨hX⟩⟩
    letI : PreservesColimit (Discrete.functor (fun j => H.obj (B j))) F := instF n B
    letI : PreservesColimit (Discrete.functor (fun j => H.obj (B j))) G := instG n B
    letI : P.IsStableUnderColimitsOfShape (Discrete (Fin n)) := by infer_instance
    refine property_app_of_retract_isColimit P α
      (Discrete.functor (fun j => H.obj (B j))) c hc hX ?_
    intro j
    exact h (B j.as)

end CategoryTheory.NatTrans
