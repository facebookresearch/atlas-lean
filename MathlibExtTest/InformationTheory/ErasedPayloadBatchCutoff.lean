/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ErasedPayloadBatchCutoff
import Mathlib.Tactic

open InformationTheory

-- With header cost 3 and survival 4/5, exactly sizes 2 and 3 maximize throughput.
-- The theorem indexes size by n+1.
example : let F := fun n : ℕ => ((n:ℝ)+1)*(4/5)^(n+1)/(3+n+1)
    ∀ j, F j=F 1 ↔ j=1 ∨ j=2 := by
  intro F
  obtain ⟨k,cut,_,ties⟩ := erased_payload_batch_cutoff 3 (4/5) (by norm_num)
    (by constructor <;> norm_num)
  have ge : 1 ≤ k := by
    by_contra! bad; have z : k=0 := by omega
    have e := cut.1; rw [z] at e; norm_num at e
  have le : k ≤ 1 := by by_contra! gt; have e := cut.2 1 gt; norm_num at e
  have eq := le_antisymm le ge; subst k
  intro j; have h := ties j
  norm_num [F] at h ⊢; exact h
