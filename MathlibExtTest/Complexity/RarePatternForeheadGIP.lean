/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RarePatternForeheadGIP

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (n : ℕ) : ∃ pick : (Fin 3 → Fin n → Bool) → Fin 3 → Bool,
    ∀ z, (univ.filter (fun i => (fun j => z j i) = pick z)).card ≤ n / 8 := by
  obtain ⟨pick,adjust,correct⟩ := rare_pattern_forehead_protocol n 3
  exact ⟨pick,fun z => (correct (fun _ => false) (fun _ => false) z).1⟩
