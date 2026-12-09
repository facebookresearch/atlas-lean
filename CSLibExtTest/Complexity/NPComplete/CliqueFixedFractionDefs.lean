/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CliqueFixedFractionDefs

namespace MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- For fixed `p` and `q`, the decision problem accepts an encoded instance exactly when it is
well formed and feasible. -/
private theorem dec_bitEncode (p q : ℕ) (i : CliqueFixedFractionInstance) :
    cliqueFixedFractionDec p q (bitEncode i) = true ↔
      WellFormed i ∧ CliqueFixedFractionFeasible p q i := by
  simp [cliqueFixedFractionDec, bitDecode_bitEncode]

/-- With fraction `1 / 1`, one vertex is a clique on all `1` vertices. -/
example : cliqueFixedFractionDec 1 1 (bitEncode ((1, []) : CliqueFixedFractionInstance)) = true :=
  (dec_bitEncode _ _ _).2 ⟨by unfold WellFormed; decide, 1, le_rfl, Finset.univ,
    by simp [SimpleGraph.isNClique_iff]⟩

/-- With fraction `2 / 1`, a clique would need twice as many vertices as the graph has. -/
example :
    WellFormed ((1, []) : CliqueFixedFractionInstance) ∧
      cliqueFixedFractionDec 2 1 (bitEncode ((1, []) : CliqueFixedFractionInstance)) = false := by
  have hf : ¬ CliqueFixedFractionFeasible 2 1 ((1, []) : CliqueFixedFractionInstance) := by
    rintro ⟨k, hk, s, hs⟩
    have := hs.card_eq ▸ Finset.card_le_univ s
    simp at this hk
    omega
  exact ⟨by unfold WellFormed; decide,
    by simp [cliqueFixedFractionDec, bitDecode_bitEncode, hf]⟩

/-- An edge listed in both orientations is malformed. -/
example :
    cliqueFixedFractionDec 1 2
        (bitEncode ((2, [(0, 1), (1, 0)]) : CliqueFixedFractionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : CliqueFixedFractionInstance) := by
    unfold WellFormed; decide
  simp [cliqueFixedFractionDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : cliqueFixedFractionDec 1 2 [true] = false := by
  have h : bitDecode (α := CliqueFixedFractionInstance) [true] = none := rfl
  simp [cliqueFixedFractionDec, h]

end MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction
