/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module
public import Mathlib.CategoryTheory.Adjunction.Quadruple
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Cohesive adjoint strings

Adapted from `SyntheticGeometry/Cohesive/Basic.lean`.

The chosen functors form an ordinary adjoint quadruple
`π₀ ⊣ disc ⊣ Γ ⊣ codisc`. The pieces functor `π₀` preserves finite products,
and `disc` is fully faithful. Mathlib's equivalence for the outer functors of
`disc ⊣ Γ ⊣ codisc` then proves that `codisc` is fully faithful.

The induced endofunctors are `shape = π₀ ⋙ disc`, `flat = Γ ⋙ disc`, and
`sharp = Γ ⋙ codisc`, with composite adjunctions `shape ⊣ flat ⊣ sharp`.

This adjoint pattern occurs in F. W. Lawvere, *Axiomatic cohesion*,
Theory and Applications of Categories 19 (2007), no. 3, 41–49, Definition 2,
<https://tac.mta.ca/tac/volumes/19/3/19-03.pdf>, and in U. Schreiber,
*Differential cohomology in a cohesive infinity-topos*, Definition 3.4.1 and Remark 3.4.2,
<https://arxiv.org/abs/1310.7930v1>.

The data below are ordinary adjunction, finite-product and full-faithfulness data.
They do not include Lawvere's Cartesian closure, extensivity, power-continuity or
Nullstellensatz conditions, or the infinity-topos hypotheses in Schreiber's definition.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

universe v u v' u'

/-- Functors `pieces, globalSections : C ⥤ D` and `discrete, codiscrete : D ⥤ C`,
with an adjoint quadruple `pieces ⊣ discrete ⊣ globalSections ⊣ codiscrete`. -/
structure CohesiveAdjointString
    (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] where
  /-- Connected components. -/
  pieces : C ⥤ D
  /-- Discrete objects. -/
  discrete : D ⥤ C
  /-- Global sections. -/
  globalSections : C ⥤ D
  /-- Codiscrete objects. -/
  codiscrete : D ⥤ C
  /-- The three adjunctions, bundled as Mathlib's adjoint quadruple. -/
  adjunctions : Adjunction.Quadruple pieces discrete globalSections codiscrete

/-- A cohesive adjoint string with finite-product-preserving pieces and a fully faithful
discrete embedding. Full faithfulness of the codiscrete embedding follows from the string. -/
class CohesiveStructure
    (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] where
  /-- The underlying four-adjoint string. -/
  adjointString : CohesiveAdjointString C D
  /-- Connected components preserve finite products. -/
  preservesFiniteProducts_π₀ : PreservesFiniteProducts adjointString.pieces
  /-- The discrete embedding is fully faithful. -/
  fullyFaithfulDisc : adjointString.discrete.FullyFaithful

namespace CohesiveStructure

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [CohesiveStructure C D]

/-- The pieces functor `π₀ := adjointString.pieces`. -/
abbrev π₀ : C ⥤ D :=
  (CohesiveStructure.adjointString (C := C) (D := D)).pieces

/-- The discrete embedding `disc := adjointString.discrete`. -/
abbrev disc : D ⥤ C :=
  (CohesiveStructure.adjointString (C := C) (D := D)).discrete

/-- The global-sections functor `Γ := adjointString.globalSections`. -/
abbrev Γ : C ⥤ D :=
  (CohesiveStructure.adjointString (C := C) (D := D)).globalSections

/-- The codiscrete embedding `codisc := adjointString.codiscrete`. -/
abbrev codisc : D ⥤ C :=
  (CohesiveStructure.adjointString (C := C) (D := D)).codiscrete

/-- The stored Mathlib quadruple `π₀ ⊣ disc ⊣ Γ ⊣ codisc`. -/
abbrev adjointQuadruple : Adjunction.Quadruple
    (π₀ (C := C) (D := D)) (disc (C := C) (D := D))
      (Γ (C := C) (D := D)) (codisc (C := C) (D := D)) :=
  (CohesiveStructure.adjointString (C := C) (D := D)).adjunctions

/-- The first adjunction `π₀ ⊣ disc` of the stored quadruple. -/
abbrev π₀DiscAdj :
    (CohesiveStructure.π₀ (C := C) (D := D)) ⊣
      CohesiveStructure.disc (C := C) (D := D) :=
  (CohesiveStructure.adjointQuadruple (C := C) (D := D)).adj₁

/-- The second adjunction `disc ⊣ Γ` of the stored quadruple. -/
abbrev discΓAdj :
    (CohesiveStructure.disc (C := C) (D := D)) ⊣
      CohesiveStructure.Γ (C := C) (D := D) :=
  (CohesiveStructure.adjointQuadruple (C := C) (D := D)).adj₂

/-- The third adjunction `Γ ⊣ codisc` of the stored quadruple. -/
abbrev ΓCodiscAdj :
    (CohesiveStructure.Γ (C := C) (D := D)) ⊣
      CohesiveStructure.codisc (C := C) (D := D) :=
  (CohesiveStructure.adjointQuadruple (C := C) (D := D)).adj₃

/-- In the triple `disc ⊣ Γ ⊣ codisc`, full faithfulness of `disc` implies
full faithfulness of `codisc` by Mathlib’s `fullyFaithfulEquiv`. -/
def fullyFaithfulCodisc : (codisc (C := C) (D := D)).FullyFaithful :=
  (adjointQuadruple (C := C) (D := D)).rightTriple.fullyFaithfulEquiv
    (CohesiveStructure.fullyFaithfulDisc (C := C) (D := D))

end CohesiveStructure

namespace Cohesive

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
  [CohesiveStructure C D]

instance pi0IsLeftAdjoint :
    (CohesiveStructure.π₀ (C := C) (D := D)).IsLeftAdjoint :=
  (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).isLeftAdjoint

instance discIsRightAdjoint :
    (CohesiveStructure.disc (C := C) (D := D)).IsRightAdjoint :=
  (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).isRightAdjoint

instance discIsLeftAdjoint :
    (CohesiveStructure.disc (C := C) (D := D)).IsLeftAdjoint :=
  (CohesiveStructure.discΓAdj (C := C) (D := D)).isLeftAdjoint

instance gammaIsRightAdjoint :
    (CohesiveStructure.Γ (C := C) (D := D)).IsRightAdjoint :=
  (CohesiveStructure.discΓAdj (C := C) (D := D)).isRightAdjoint

instance gammaIsLeftAdjoint :
    (CohesiveStructure.Γ (C := C) (D := D)).IsLeftAdjoint :=
  (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).isLeftAdjoint

instance codiscIsRightAdjoint :
    (CohesiveStructure.codisc (C := C) (D := D)).IsRightAdjoint :=
  (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).isRightAdjoint

instance pi0PreservesFiniteProducts :
    PreservesFiniteProducts (CohesiveStructure.π₀ (C := C) (D := D)) :=
  CohesiveStructure.preservesFiniteProducts_π₀ (C := C) (D := D)

instance discFull : (CohesiveStructure.disc (C := C) (D := D)).Full :=
  (CohesiveStructure.fullyFaithfulDisc (C := C) (D := D)).full

instance discFaithful : (CohesiveStructure.disc (C := C) (D := D)).Faithful :=
  (CohesiveStructure.fullyFaithfulDisc (C := C) (D := D)).faithful

instance codiscFull : (CohesiveStructure.codisc (C := C) (D := D)).Full :=
  (CohesiveStructure.fullyFaithfulCodisc (C := C) (D := D)).full

instance codiscFaithful : (CohesiveStructure.codisc (C := C) (D := D)).Faithful :=
  (CohesiveStructure.fullyFaithfulCodisc (C := C) (D := D)).faithful

/-- The monad induced by `π₀ ⊣ disc`, with functor `π₀ ⋙ disc` and unit `π₀DiscAdj.unit`. -/
abbrev shape : Monad C :=
  (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).toMonad

/-- The comonad induced by `disc ⊣ Γ`, with functor `Γ ⋙ disc` and counit `discΓAdj.counit`. -/
abbrev flat : Comonad C :=
  (CohesiveStructure.discΓAdj (C := C) (D := D)).toComonad

/-- The monad induced by `Γ ⊣ codisc`, with functor `Γ ⋙ codisc` and unit `ΓCodiscAdj.unit`. -/
abbrev sharp : Monad C :=
  (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).toMonad

/-- The composite adjunction `(π₀ ⋙ disc) ⊣ (Γ ⋙ disc)`, namely `shape ⊣ flat`. -/
abbrev shapeFlatAdj : (shape C D).toFunctor ⊣ (flat C D).toFunctor :=
  (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).comp
    (CohesiveStructure.discΓAdj (C := C) (D := D))

/-- The composite adjunction `(Γ ⋙ disc) ⊣ (Γ ⋙ codisc)`, namely `flat ⊣ sharp`. -/
abbrev flatSharpAdj : (flat C D).toFunctor ⊣ (sharp C D).toFunctor :=
  (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).comp
    (CohesiveStructure.discΓAdj (C := C) (D := D))

end Cohesive

end CategoryTheory
