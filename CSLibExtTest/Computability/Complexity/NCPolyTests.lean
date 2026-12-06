/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.NCPoly

namespace Cslib.Complexity.Classes

/-- A promise problem in NC(poly) has disjoint yes and no sets: the circuit cannot both accept
and reject the same input. -/
example {Yes No : Set (List Bool)} (h : (Yes, No) ∈ NCPoly) : Disjoint Yes No := by
  obtain ⟨p, q, C, -, hC⟩ := (mem_NCPoly Yes No).1 h
  refine Set.disjoint_left.2 fun x hY hN => ?_
  obtain ⟨-, -, -, -, -, hx⟩ := hC x.length
  exact (hx x rfl).2 hN ((hx x rfl).1 hY)

/-- Shrinking the promise keeps a problem in NC(poly): no condition is imposed outside the yes
and no sets, so the same circuit family decides any smaller pair. -/
example {Yes No Yes' No' : Set (List Bool)} (h : (Yes, No) ∈ NCPoly) (hY : Yes' ⊆ Yes)
    (hN : No' ⊆ No) : (Yes', No') ∈ NCPoly := by
  obtain ⟨p, q, C, hU, hC⟩ := (mem_NCPoly Yes No).1 h
  refine (mem_NCPoly Yes' No').2 ⟨p, q, C, hU, fun n => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, hx⟩ := hC n
  exact ⟨h1, h2, h3, h4, h5, fun x hx' =>
    ⟨fun hy => (hx x hx').1 (hY hy), fun hn => (hx x hx').2 (hN hn)⟩⟩

end Cslib.Complexity.Classes
