/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.HalinHamiltonicity

namespace HalinHamiltonicityTest
open SimpleGraph SimpleGraph.Halin

-- A wheel on five vertices: center 1, marked leaf 0. The child fan has arity three.
private def wheel : Presentation (Fin 5) :=
  ⟨0, 1, .snoc (.pair (.leaf 2) (.leaf 3)) (.leaf 4)⟩
example : wheel.rim = [0, 2, 3, 4, 0] := by decide +kernel
example : wheel.tour? .stem = some [0, 2, 1, 3, 4, 0] := by decide +kernel
example : wheel.graph.IsHamiltonian :=
  hamiltonian wheel (by unfold Presentation.Valid; decide +kernel)

-- A nonwheel: mark 0, then 1 with children 2 and 3; 3 has children 4, 5, 6.
-- Vertex 3 has tree degree four. Which leaves are consecutive matters at the 2|4 seam.
private def sample : Presentation (Fin 7) :=
  ⟨0, 1, .pair (.leaf 2) (.node 3 (.snoc (.pair (.leaf 4) (.leaf 5)) (.leaf 6)))⟩
private theorem valid : sample.Valid := by unfold Presentation.Valid; decide +kernel
private instance : DecidableRel sample.graph.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ sample.stems ++ sample.rim.zip sample.rim.tail ∨
    (y, x) ∈ sample.stems ++ sample.rim.zip sample.rim.tail)))
private instance : DecidableRel sample.tree.Adj := fun x y => inferInstanceAs
  (Decidable (x ≠ y ∧ ((x, y) ∈ sample.stems ∨ (y, x) ∈ sample.stems)))
example : sample.vertices = [0, 1, 2, 3, 4, 5, 6] ∧ sample.rim = [0, 2, 4, 5, 6, 0] := by
  decide +kernel
example : sample.graph.Adj 2 4 ∧ ¬sample.graph.Adj 2 5 ∧ ¬sample.tree.Adj 2 4 := by decide +kernel
example : sample.tree.degree 3 = 4 ∧ sample.tree.degree 1 = 3 ∧ sample.tree.degree 4 = 1 := by
  decide +kernel
example : sample.tree.IsTree := underlying_isTree sample valid
example : sample.tour? .stem = some [0, 2, 1, 3, 4, 5, 6, 0] ∧
    sample.tour? .first = some [0, 1, 2, 4, 3, 5, 6, 0] ∧
    sample.tour? .last = some [0, 1, 3, 6, 5, 4, 2, 0] := by decide +kernel
example : (sample.graph.deleteEdges {s(0, 6)}).IsHamiltonian :=
  deletion_hamiltonian sample valid .last
example : sample.graph.IsHamiltonian := isHamiltonian_of_isHalin ⟨sample, valid, rfl⟩

-- Repeat a vertex in a presentation covering the whole label type; separately use
-- distinct labels without covering the type. Both defects must reject a tour.
private def repeated : Presentation (Fin 4) :=
  ⟨0, 1, .snoc (.pair (.leaf 2) (.leaf 3)) (.leaf 2)⟩
private def missing : Presentation (Fin 5) := ⟨0, 1, .pair (.leaf 2) (.leaf 3)⟩
example : repeated.tour? .last = none ∧ missing.tour? .first = none := by decide +kernel

-- Unlike the checked constructor, the raw tour always returns a list. A missing
-- ambient label stays missing, and repeated tree labels can become a repeated tour vertex.
example : missing.tour .stem = [0, 2, 1, 3, 0] ∧ (4 : Fin 5) ∉ missing.tour .stem ∧
    ¬(repeated.tour .last).tail.Nodup := by decide +kernel

end HalinHamiltonicityTest
