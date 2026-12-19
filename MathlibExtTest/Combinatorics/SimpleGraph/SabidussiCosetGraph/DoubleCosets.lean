/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import MathlibExt.Combinatorics.SimpleGraph.SabidussiCosetGraph.DoubleCosets

namespace SabidussiDoubleCosetsTest
open SimpleGraph SimpleGraph.Sabidussi

-- A non-faithful transitive action: the full stabilizer gives a one-vertex coset space.
example {A : Type*} [Group A] (good : Admissible (⊤ : Subgroup A) ∅) :
    (cosetTranslations good).ker = ⊤ := by
  rw [kernel_cosetTranslations, Subgroup.normalCore_eq_self]

end SabidussiDoubleCosetsTest
