/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module
public import Mathlib.CategoryTheory.Adjunction.Quadruple
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Cohesive categories

Adapted from `SyntheticGeometry/Cohesive/Basic.lean`.

A cohesive structure is an adjoint quadruple

π₀ ⊣ disc ⊣ Γ ⊣ codisc

with fully faithful discrete and codiscrete embeddings and finite-product-preserving connected
components. This file records only the generic categorical core used by the smooth and formal
geometric models.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory

universe v u v' u'

/-- The four endpoint functors of a cohesive adjoint string together with their three adjacent
adjunctions.  Mathlib's `Adjunction.Quadruple` owns all adjunction coherence. -/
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

/-- A cohesive structure is an adjoint string whose connected-components functor preserves finite
products and whose discrete and codiscrete endpoints are fully faithful. -/
class CohesiveStructure
    (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D] where
  /-- The underlying four-adjoint string. -/
  adjointString : CohesiveAdjointString C D
  /-- Connected components preserve finite products. -/
  preservesFiniteProducts_π₀ : PreservesFiniteProducts adjointString.pieces
  /-- The discrete embedding is fully faithful. -/
  fullyFaithfulDisc : adjointString.discrete.FullyFaithful
  /-- The codiscrete embedding is fully faithful. -/
  fullyFaithfulCodisc : adjointString.codiscrete.FullyFaithful

namespace CohesiveStructure

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [CohesiveStructure C D]

/-- Connected components. -/
abbrev π₀ : C ⥤ D :=
  (CohesiveStructure.adjointString (C := C) (D := D)).pieces

/-- Discrete objects. -/
abbrev disc : D ⥤ C :=
  (CohesiveStructure.adjointString (C := C) (D := D)).discrete

/-- Global sections. -/
abbrev Γ : C ⥤ D :=
  (CohesiveStructure.adjointString (C := C) (D := D)).globalSections

/-- Codiscrete objects. -/
abbrev codisc : D ⥤ C :=
  (CohesiveStructure.adjointString (C := C) (D := D)).codiscrete

/-- The Mathlib adjoint quadruple carried by the cohesive adjoint string. -/
abbrev adjointQuadruple : Adjunction.Quadruple
    (π₀ (C := C) (D := D)) (disc (C := C) (D := D))
      (Γ (C := C) (D := D)) (codisc (C := C) (D := D)) :=
  (CohesiveStructure.adjointString (C := C) (D := D)).adjunctions

/-- Connected components are left adjoint to the discrete embedding. -/
abbrev π₀DiscAdj :
    (CohesiveStructure.π₀ (C := C) (D := D)) ⊣
      CohesiveStructure.disc (C := C) (D := D) :=
  (CohesiveStructure.adjointQuadruple (C := C) (D := D)).adj₁

/-- The discrete embedding is left adjoint to global sections. -/
abbrev discΓAdj :
    (CohesiveStructure.disc (C := C) (D := D)) ⊣
      CohesiveStructure.Γ (C := C) (D := D) :=
  (CohesiveStructure.adjointQuadruple (C := C) (D := D)).adj₂

/-- Global sections are left adjoint to the codiscrete embedding. -/
abbrev ΓCodiscAdj :
    (CohesiveStructure.Γ (C := C) (D := D)) ⊣
      CohesiveStructure.codisc (C := C) (D := D) :=
  (CohesiveStructure.adjointQuadruple (C := C) (D := D)).adj₃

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

/-- The cohesive shape monad disc ∘ π₀. -/
abbrev shape : Monad C :=
  (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).toMonad

/-- The cohesive flat comonad disc ∘ Γ. -/
abbrev flat : Comonad C :=
  (CohesiveStructure.discΓAdj (C := C) (D := D)).toComonad

/-- The cohesive sharp monad codisc ∘ Γ. -/
abbrev sharp : Monad C :=
  (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).toMonad

/-- The modal adjunction shape ⊣ flat. -/
abbrev shapeFlatAdj : (shape C D).toFunctor ⊣ (flat C D).toFunctor :=
  (CohesiveStructure.π₀DiscAdj (C := C) (D := D)).comp
    (CohesiveStructure.discΓAdj (C := C) (D := D))

/-- The modal adjunction flat ⊣ sharp. -/
abbrev flatSharpAdj : (flat C D).toFunctor ⊣ (sharp C D).toFunctor :=
  (CohesiveStructure.ΓCodiscAdj (C := C) (D := D)).comp
    (CohesiveStructure.discΓAdj (C := C) (D := D))

end Cohesive

end CategoryTheory
