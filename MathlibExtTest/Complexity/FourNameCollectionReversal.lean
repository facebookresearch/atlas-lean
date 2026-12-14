/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FourNameCollectionReversal
import Mathlib.Tactic

-- Insert the positive number of copies of each new name into a shorter
-- complete word. Multiplicities count raw tickets, not inclusion-exclusion
-- or a signed linear combination of powers.
private def complete : List ℕ → ℕ → ℕ
  | [], n => if n=0 then 1 else 0
  | a::w, n => ((List.range n).map fun i => n.choose (i+1)*a^(i+1)*complete w (n-(i+1))).sum
private def collisions (w : List ℕ) := (w.map fun x => x*x).sum

example : let a := [16,68,69,119]; let b := [17,50,102,103]
          collisions a=collisions b ∧ complete b 4<complete a 4 ∧ complete a 9<complete b 9 := by
  decide
