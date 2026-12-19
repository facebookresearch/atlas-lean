/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HammingLipschitzMeanEnvelope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (A : Finset (BoolCube n)) (ne : A.Nonempty) :
    let U := fun x => A.inf' ne (fun a => (0 : ℝ) + hammingDist x a)
    let L := fun x => A.sup' ne (fun a => (0 : ℝ) - hammingDist x a)
    let net := fun x => A.inf' ne (fun a => (hammingDist x a : ℝ))
    (𝔼 x, U x) - (𝔼 x, L x) = 2 * (𝔼 x, net x) := by
  intro U L net
  have e := (hamming_lipschitz_mean_envelope A ne (fun _ => 0)
    (by intros; simp)).2.2.2.2 (by simp)
  change ((𝔼 x, U x) - (𝔼 x, L x)) / 2 = (𝔼 x, net x) at e
  linarith only [e]
