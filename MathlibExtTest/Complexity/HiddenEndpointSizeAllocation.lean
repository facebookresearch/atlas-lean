/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HiddenEndpointSizeAllocation
import Mathlib.Tactic

-- Draw two DIFFERENT endpoint ranks by direct counting of ordered positions.
-- At each extension choose the growing panel with the indicated frequency.
-- Two different initial allocations (2,6) and (3,5) agree at all five probes.
example :
    let raw := fun (a b : ℕ) =>
      let xs := List.replicate a false ++ List.replicate b true
      let wins := (xs.flatMap fun i => xs.map fun j => if i=j then 0 else 1).sum
      (wins:ℚ)/((a+b)*(a+b-1:ℕ))
    let report := fun a b p g k => (g:ℚ)*(p*raw (a+k) b+(1-p)*raw a (b+k))
    (List.range 5).map (report 2 6 (1/4) 1)=(List.range 5).map (report 3 5 (3/8) (4/5)) := by
  norm_num [List.range_succ,List.replicate_succ,List.sum_cons]
