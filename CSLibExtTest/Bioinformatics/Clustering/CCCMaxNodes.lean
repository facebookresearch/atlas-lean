/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Clustering.CCCMaxNodes
meta import CSLibExt.Bioinformatics.Clustering.CCCMaxNodes

/-! # Exact contiguous-column coherence: finite oracle and boundary examples -/

namespace Cslib.Bioinformatics.CCC.Tests

-- An ordinary module import must expose the specification used by the output theorem.
example {R C : Nat} {α : Type*} [DecidableEq α] (A : Fin R → Fin C → α) (x : Rectangle R)
    (hx : x ∈ maximalRectangles A) (i j : Fin R) (hi : i ∈ x.rowIds) (hj : j ∈ x.rowIds)
    (k : Fin C) (hl : x.first ≤ k.val) (hr : k.val < x.stop) : A i k = A j k := by
  have hm := (mem_maximalRectangles_iff A x).mp hx
  unfold Maximal at hm
  obtain ⟨hc, _⟩ := hm
  unfold Coherent at hc
  exact hc.2.2.2 i hi j hj k hl hr

private def duplicateRows (_ : Fin 2) (j : Fin 2) : Bool := j == 1
private def firstTag : Symbol 2 Bool := .inl (0, false)
private def lastTag : Symbol 2 Bool := .inl (1, true)

-- The first symbol alone is an implicit edge point; the last symbol alone is an explicit branch
-- with an equal-count predecessor. Only the full two-column rectangle survives.
#guard [firstTag] ∉ branchLabels duplicateRows
#guard [lastTag] ∈ branchLabels duplicateRows
#guard [firstTag, lastTag] ∈ branchLabels duplicateRows
#guard [lastTag] ∉ maxNodes duplicateRows
#guard (leaves duplicateRows [lastTag]).card == 2
#guard (leaves duplicateRows [firstTag, lastTag]).card == 2
#guard maximalRectangles duplicateRows == {⟨Finset.univ, 0, 2⟩}
#guard [] ∉ maxNodes duplicateRows

private def splitRows (i j : Fin 2) : Bool := if j == 0 then false else i == 0

-- The two rows agree in column zero and disagree in column one, so the first column alone
-- forms a maximal rectangle on both rows.
#guard maximalRectangles splitRows == {⟨Finset.univ, 0, 1⟩}
#guard maximalRectangles (fun (_ : Fin 1) (_ : Fin 3) => true) == ∅
#guard maximalRectangles (fun (_ : Fin 3) (_ : Fin 0) => true) == ∅

private def oracle {R C : Nat} (A : Fin R → Fin C → Bool) : Finset (Rectangle R) := Id.run do
  let mut candidates : List (Rectangle R) := []
  for mask in List.range (2 ^ R) do
    let ids := (List.finRange R).filter fun i => mask.testBit i.val
    for l in List.range C do
      for e in List.range (C + 1) do
        if ids.length ≥ 2 && l < e && ids.all (fun i => ids.all (fun j =>
            (List.finRange C).all (fun k => k.val < l || e ≤ k.val || A i k == A j k))) then
          candidates := ⟨ids.toFinset, l, e⟩ :: candidates
  return (candidates.filter fun x => !candidates.any fun y =>
    x != y && x.rowIds ⊆ y.rowIds && y.first ≤ x.first && x.stop ≤ y.stop).toFinset

private def checkSize (r c : Nat) : Bool :=
  (List.range (2 ^ (r*c))).all fun mask =>
    let m (i : Fin r) (j : Fin c) := mask.testBit (i.val*c + j.val)
    maximalRectangles m == oracle m

-- Every binary matrix of each shape up through 3 × 3; the reference filters all coherent
-- row-subset/interval pairs by global containment, without using suffixes or extension tests.
#guard (List.range 4).all fun r => (List.range 4).all fun c => checkSize r c

end Cslib.Bioinformatics.CCC.Tests
