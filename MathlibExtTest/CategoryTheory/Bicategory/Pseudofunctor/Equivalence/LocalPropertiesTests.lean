/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.LocalProperties
import Batteries.Tactic.Lint

/-! Generic invariance clients import only the canonical bicategory owner. -/

namespace CategoryTheory.LocalPropertiesBoundaryClients
open Bicategory
open scoped Pseudofunctor.StrongTrans
universe uA vA wA uB vB wB
variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B] {F G : Pseudofunctor A B}
example (e : Bicategory.Equivalence F G) (h : F.IsLocallyFaithful) : G.IsLocallyFaithful :=
  Pseudofunctor.isLocallyFaithful_of_equivalence e h
example (e : Bicategory.Equivalence F G) (h : F.IsLocallyFull) : G.IsLocallyFull :=
  Pseudofunctor.isLocallyFull_of_equivalence e h
example (e : Bicategory.Equivalence F G) : F.IsLocallyFaithful ↔ G.IsLocallyFaithful :=
  Pseudofunctor.isLocallyFaithful_iff_of_equivalence e
example (e : Bicategory.Equivalence F G) : F.IsLocallyFull ↔ G.IsLocallyFull :=
  Pseudofunctor.isLocallyFull_iff_of_equivalence e
end CategoryTheory.LocalPropertiesBoundaryClients
#print axioms CategoryTheory.Pseudofunctor.isLocallyFaithful_of_equivalence
#print axioms CategoryTheory.Pseudofunctor.isLocallyFull_of_equivalence
#print axioms CategoryTheory.Pseudofunctor.isLocallyFaithful_iff_of_equivalence
#print axioms CategoryTheory.Pseudofunctor.isLocallyFull_iff_of_equivalence
#lint only unusedArguments in
  MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.LocalProperties
