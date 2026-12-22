/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReplicatedMaximumSummandRecovery
import Mathlib.Tactic

-- Equal ordinary sums need not orient the two sources. Count the integer
-- ticket pairs and triples without using the convolution recurrence.
example :
    let a := [0,0,1,3]; let b := [0,1,1,2]
    let add := fun (x y : List ℕ) => x.flatMap fun i => y.map fun j => i+j
    let rep := fun (x : List ℕ) => x.flatMap fun i => x.map fun j => max i j
    let hist := fun (x : List ℕ) => (List.range 7).map fun j => x.count j
    hist (add a b)=hist (add b a) ∧ hist (add (rep a) b)≠hist (add (rep b) a) := by decide
