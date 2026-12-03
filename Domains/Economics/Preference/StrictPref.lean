/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Preference.Basic

/-! # Strict preference and reverse comparisons -/

namespace MathlibExt.Economics.Preference

/-- **Strict preference and reverse comparisons.** In a complete transitive preference $P$,
$a$ is strictly preferred to $b$ if and only if $b$ is not at least as good as $a$. Completeness
supplies the forward weak comparison when the reverse one fails. -/
public theorem strictPref_iff_not_reverse {α : Type*} (P : Preference α) (a b : α) :
    P.StrictPref a b ↔ ¬ P.R b a :=
  ⟨fun h => h.2, fun h => ⟨(P.complete a b).resolve_right h, h⟩⟩

end MathlibExt.Economics.Preference
