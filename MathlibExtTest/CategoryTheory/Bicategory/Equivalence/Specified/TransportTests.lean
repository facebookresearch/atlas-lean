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

public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Transport

/-!
# Public clients for specified-equivalence transport functors

These clients exercise the four generic pre/postcomposition equivalences, the
heterogeneous transport equivalence, and the four historical adjoint-
equivalence signatures.
-/

@[expose] public section

namespace MathlibExtTest.Bicategory.SpecifiedTransport

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.SpecifiedEquivalence

universe w v u

variable {C : Type u} [Bicategory.{w, v} C]
  {a b E0 X E1 Y : C}

/-- Generic specified forward postcomposition. -/
theorem specified_postcomp_client
    (e : SpecifiedEquivalence a b) (x : C) :
    (postcomp x e.hom).IsEquivalence :=
  e.isEquivalence_postcomp x

/-- Generic specified inverse postcomposition. -/
theorem specified_postcomp_inv_client
    (e : SpecifiedEquivalence a b) (x : C) :
    (postcomp x e.inv).IsEquivalence :=
  e.isEquivalence_postcomp_inv x

/-- Generic specified forward precomposition. -/
theorem specified_precomp_client
    (e : SpecifiedEquivalence a b) (z : C) :
    (precomp z e.hom).IsEquivalence :=
  e.isEquivalence_precomp z

/-- Generic specified inverse precomposition. -/
theorem specified_precomp_inv_client
    (e : SpecifiedEquivalence a b) (z : C) :
    (precomp z e.inv).IsEquivalence :=
  e.isEquivalence_precomp_inv z

/-- Heterogeneous transport by independent specified equivalences. -/
theorem transport_functor_equivalence_client
    (e0 : SpecifiedEquivalence E0 X)
    (e1 : SpecifiedEquivalence E1 Y) :
    (transportFunctor e0 e1).IsEquivalence :=
  transportFunctor_isEquivalence e0 e1

/-- Historical forward postcomposition signature remains available. -/
theorem historic_postcomp_client (e : a ≌ b) (x : C) :
    (postcomp x e.hom).IsEquivalence :=
  CategoryTheory.Bicategory.isEquivalence_postcomp x e

/-- Historical inverse postcomposition signature remains available. -/
theorem historic_postcomp_inv_client (e : a ≌ b) (x : C) :
    (postcomp x e.inv).IsEquivalence :=
  CategoryTheory.Bicategory.isEquivalence_postcomp_inv x e

/-- Historical forward precomposition signature remains available. -/
theorem historic_precomp_client (e : a ≌ b) (z : C) :
    (precomp z e.hom).IsEquivalence :=
  CategoryTheory.Bicategory.isEquivalence_precomp e z

/-- Historical inverse precomposition signature remains available. -/
theorem historic_precomp_inv_client (e : a ≌ b) (z : C) :
    (precomp z e.inv).IsEquivalence :=
  CategoryTheory.Bicategory.isEquivalence_precomp_inv e z

end MathlibExtTest.Bicategory.SpecifiedTransport
