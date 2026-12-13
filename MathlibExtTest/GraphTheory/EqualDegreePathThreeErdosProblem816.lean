/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.EqualDegreePathThreeErdosProblem816

/-! # Boundary checks for the three-edge path theorem -/

namespace MathlibExtTest.GraphTheory.EqualDegreePathThree

open SimpleGraph MathlibExt.GraphTheory.EqualDegreePathThreeErdosProblem816Wanted

-- Three edges can form a closed walk in a triangle, but never a three-edge simple path.
example : ¬ HasEqualDegreePathThree (⊤ : SimpleGraph (Fin 3)) := by
  rintro ⟨_, _, _, _, p, hp, hlen⟩
  have h := hp.length_lt
  simp [hlen] at h

-- In the complete four-vertex graph, the four displayed vertices give a positive witness.
example : HasEqualDegreePathThree (⊤ : SimpleGraph (Fin 4)) := by
  classical
  let G : SimpleGraph (Fin 4) := ⊤
  have h₁ : G.Adj 0 1 := by decide
  have h₂ : G.Adj 1 2 := by decide
  have h₃ : G.Adj 2 3 := by decide
  refine ⟨0, 3, by decide, ?_, .cons h₁ (.cons h₂ (.cons h₃ .nil)), ?_, rfl⟩
  · have count (v : Fin 4) [Fintype ((⊤ : SimpleGraph (Fin 4)).neighborSet v)] :
        (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
      have hh : (⊤ : SimpleGraph (Fin 4)).neighborFinset v = Finset.univ.erase v := by
        ext w
        simp [ne_comm]
      rw [← card_neighborFinset_eq_degree, hh, Finset.card_erase_of_mem (Finset.mem_univ v)]
      decide
    let _ : DecidableRel (⊤ : SimpleGraph (Fin 4)).Adj := fun _ _ => Classical.propDecidable _
    exact (count 0).trans (count 3).symm
  · simp [Walk.isPath_def]

-- Exercise the original quantifiers at the included endpoint.
example (G : SimpleGraph (Fin (2 * 600 + 1))) (h : 600 ^ 2 + 600 + 1 ≤ G.edgeSet.ncard) :
    HasEqualDegreePathThree G := equalDegreePathThree_holds 600 (by decide) G h

-- The general theorem at its least case `n = 2`; at `n = 1` the triangle above fails.
example (G : SimpleGraph (Fin (2 * 2 + 1))) (h : 2 ^ 2 + 2 + 1 ≤ G.edgeSet.ncard) :
    HasEqualDegreePathThree G := hasEqualDegreePathThree_of_two_le (by decide) G h

/--
info: 'MathlibExt.GraphTheory.EqualDegreePathThreeErdosProblem816Wanted.equalDegreePathThree_holds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms equalDegreePathThree_holds

/--
info: 'MathlibExt.GraphTheory.EqualDegreePathThreeErdosProblem816Wanted.hasEqualDegreePathThree_of_two_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasEqualDegreePathThree_of_two_le

end MathlibExtTest.GraphTheory.EqualDegreePathThree
