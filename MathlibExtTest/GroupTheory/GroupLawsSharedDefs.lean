/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.GroupLawsSharedDefs

namespace MathlibExt.GroupTheory.GroupLawsShared

open MathlibExt.GroupTheory.QuasivarietyMaximalSubquasivarietiesKourovka14Problem25Wanted
  (QuasiIdentity)

/-- Every member of a set of laws is a consequence of it. -/
example (W : Set (FreeGroup ℕ)) (w : FreeGroup ℕ) (hw : w ∈ W) : LawConsequence W w :=
  fun _ _ hG v hv f => hG v (by rw [Set.mem_singleton_iff.mp hv]; exact hw) f

/-- The trivial word is a consequence of the empty set of laws. -/
example : LawConsequence ∅ 1 :=
  fun _ _ _ v hv f => by rw [Set.mem_singleton_iff.mp hv, map_one]

/-- The empty set of laws is its own independent basis. -/
example : HasIndependentLawBasis ∅ :=
  ⟨∅, fun _ => Iff.rfl, fun _ hb => hb.elim⟩

/-- Every member of a set of quasi-identities is a consequence of it. -/
example (Q : Set QuasiIdentity) (q : QuasiIdentity) (hq : q ∈ Q) :
    QuasiIdentityConsequence Q q :=
  fun _ _ hG => hG q hq

end MathlibExt.GroupTheory.GroupLawsShared
