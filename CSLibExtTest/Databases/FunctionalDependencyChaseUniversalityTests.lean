/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.FunctionalDependencyChaseUniversality

/-!
# Tests for universality of the chase for functional dependencies

If the rows of the input already lie in a set of atoms satisfying the dependencies, so do the rows
of the final atom set of every successful chase sequence; and the chase homomorphism followed by
a map into such a set agrees with the map on every tuple.
-/

open Cslib.Databases Cslib.Databases.FDChase

namespace CSLibExtTest.Databases.FunctionalDependencyChaseUniversalityTests

variable {S : RelationalSchema} {C V : Type*} [LinearOrder V]
  {deps : (R : S.Name) → Set (FD (S.Attr R))} {I : AtomSet S C V}

example (s : Sequence deps I) {J : AtomSet S C V} (hJ : s.outcome = some J)
    (T : (R : S.Name) → Set (S.Attr R → C ⊕ V)) (hT : ∀ R, ∀ f ∈ deps R, f.HoldsIn (T R))
    (hI : ∀ R, ∀ u ∈ I.val R, u ∈ T R) (R : S.Name) (u : S.Attr R → C ⊕ V) (hu : u ∈ J.val R) :
    u ∈ T R :=
  (s.universal hJ T hT id hI (ι := Empty) Empty.elim Empty.elim (funext nofun)).1 R u hu

example (s : Sequence deps I) {J : AtomSet S C V} (hJ : s.outcome = some J)
    (T : (R : S.Name) → Set (S.Attr R → C ⊕ V)) (hT : ∀ R, ∀ f ∈ deps R, f.HoldsIn (T R))
    (g : C ⊕ V → C ⊕ V) (hg : ∀ R, ∀ u ∈ I.val R, g ∘ u ∈ T R) (t : C ⊕ V) :
    g (s.hom hJ t) = g t :=
  congrFun (s.universal hJ T hT g hg (ι := Unit) (fun _ => t) (fun _ => g t) rfl).2 ()

end CSLibExtTest.Databases.FunctionalDependencyChaseUniversalityTests
