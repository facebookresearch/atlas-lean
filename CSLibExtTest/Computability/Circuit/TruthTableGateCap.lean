/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.TruthTableGateCap
import Cslib.Computability.Circuit.Boolean.Complexity

open Cslib.Circuits Set

-- One input supplies one of the four unary Boolean tables, for free, no matter how many
-- outputs are requested. No completeness or gate fan-in bound is needed for compression.
example {σ : Signature} (I : Interpretation σ Bool) {m : ℕ} (c : Circuit σ 1 m) :
    ∃ d : Circuit σ 1 m, d.eval I = c.eval I ∧ d.size ≤ 3 :=
  c.exists_equivalent_size_le_truthTables I

-- There are two nullary tables and no input projections in the zero-input case.
example {σ : Signature} (I : Interpretation σ Bool) {m : ℕ} (c : Circuit σ 0 m) :
    ∃ d : Circuit σ 0 m, d.eval I = c.eval I ∧ d.size ≤ 2 :=
  c.exists_equivalent_size_le_truthTables I

-- Even thousands of gates copying input projections add nothing to the synthesis budget.
example {σ : Signature} {n g : ℕ} (p : Program σ n g) (I : Interpretation σ Bool)
    (copies : available I p ⊆ inputs n) : Synthesis I (inputs n) (available I p) 0 := by
  have heq := Set.Subset.antisymm copies (inputs_subset_available (I := I) p)
  simpa only [heq, Nat.sub_self] using p.synthesis_available_of_distinct_count I

-- A complete basis with no primitive NAND: AND, OR, NOT, and Boolean constants.
example : ∃ d : Circuit Boolean.signature 2 1,
    d.Computes Boolean.interpretation (single fun x ↦ !(x 0 && x 1)) ∧ d.size ≤ 14 :=
  exists_nand_size_le_fourteen Boolean.interpretation
