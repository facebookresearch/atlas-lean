/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.TranscendenceBasisExistsCardinal

/-!
# Tests for transcendence bases

Every field extension has a transcendence basis, and a second one indexed by a set has the same
cardinality.
-/

namespace MathlibExtTest.FieldTheory.TranscendenceBasisExistsCardinal

open MetaMathlibExt

example (F E : Type) [Field F] [Field E] [Algebra F E] :
    ∃ s : Set E, IsTranscendenceBasis F ((↑) : s → E) :=
  (exists_isTranscendenceBasis_and_cardinalMk_eq.{0, 0, 0} F E).1

example (F E : Type) [Field F] [Field E] [Algebra F E] (s t : Set E)
    (hs : IsTranscendenceBasis F ((↑) : s → E)) (ht : IsTranscendenceBasis F ((↑) : t → E)) :
    Cardinal.mk s = Cardinal.mk t :=
  (exists_isTranscendenceBasis_and_cardinalMk_eq F E).2 hs ht

end MathlibExtTest.FieldTheory.TranscendenceBasisExistsCardinal
