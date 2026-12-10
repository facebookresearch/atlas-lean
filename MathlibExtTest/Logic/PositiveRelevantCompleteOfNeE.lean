/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.PositiveRelevantCompleteOfNeE
import MathlibExt.Logic.PositiveRelevant.Separation

/-!
# Strict semantic inclusions for positive relevant logics

Completeness and soundness transfer the strict syntactic inclusions to the structural
frame classes of TWJ⁺, C⁺, T⁺ and R⁺.

Source: S. B. Knudstorp, *Undecidability in relevant logic*,
[§2.2](https://arxiv.org/abs/2605.29880v2).
-/

public section

namespace MathlibExtTest.Logic.PositiveRelevantCompleteOfNeE

open MathlibExt.Logic.PositiveRelevant

private theorem semantic_eq (L : System) (hne : L ≠ .e) :
    classLogic.{0} (fun F => F.ForSystem L) = L.logic := by
  apply Set.Subset.antisymm (complete_of_ne_e L hne)
  exact fun _ ha _ F hF => F.sound hF ha

/-- TWJ⁺ structural validity is strictly contained in C⁺ structural validity. -/
theorem twj_ssubset_c : classLogic.{0} (fun F => F.ForSystem .twj) ⊂
    classLogic.{0} (fun F => F.ForSystem .c) := by
  rw [semantic_eq .twj (by decide), semantic_eq .c (by decide)]
  exact Frame.twj_ssubset_c

/-- C⁺ structural validity is strictly contained in T⁺ structural validity. -/
theorem c_ssubset_t : classLogic.{0} (fun F => F.ForSystem .c) ⊂
    classLogic.{0} (fun F => F.ForSystem .t) := by
  rw [semantic_eq .c (by decide), semantic_eq .t (by decide)]
  exact properExtensions.1

/-- T⁺ structural validity is strictly contained in R⁺ structural validity. -/
theorem t_ssubset_r : classLogic.{0} (fun F => F.ForSystem .t) ⊂
    classLogic.{0} (fun F => F.ForSystem .r) := by
  rw [semantic_eq .t (by decide), semantic_eq .r (by decide)]
  exact properExtensions.2.1.trans properExtensions.2.2

end MathlibExtTest.Logic.PositiveRelevantCompleteOfNeE
