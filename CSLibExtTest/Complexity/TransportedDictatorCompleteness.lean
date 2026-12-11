/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.TransportedDictatorCompleteness
import Mathlib.Tactic.NormNum

open LocalTestWanted Finset
open scoped BigOperators

open Classical in
example {K R : Type*} [Fintype R] (T : LocalTest (K → Bool) Bool R (Fin 2)) (label : K)
    (β : ℝ) (pos : 0 ≤ β)
    (ok : β ≤ 𝔼 s, if T.decision s (fun i => T.query (s,i) label) then (1:ℝ) else 0) :=
  (transported_dictator_completeness (U := Unit) (J := Bool) 2 T (fun _ j => j)
    (fun _ _ => Equiv.refl K) (fun _ => label) (fun _ => label) β pos (fun _ => ok)).1
