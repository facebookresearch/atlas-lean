/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.SNPRDistanceAgreementDigraphs

/-!
# Checks on the root convention, extension rules and leaf-labelled isomorphism
-/

@[expose] public section

namespace Phylogenetics.SNPR

-- The single-leaf network, and an invalid network with parallel edges to that leaf.
example : isNetwork 1 [(0, 1)] = true ∧ isNetwork 1 [(0, 1), (0, 1)] = false := by decide

-- Root and leaf labels cannot be renamed; internal vertices and edge order can be.
example : labelledIso 2 [(0, 3), (3, 1), (3, 2)] [(4, 2), (0, 4), (4, 1)] = true := by decide
example : labelledIso 2 [(0, 1)] [(0, 2)] = false := by decide

-- An unmarked new tail can grow into an isolated leaf (E1), but not from the marked root.
example : canGrow 1 [(0, 2), (2, 1)] [] (2, 1) = true := by decide
example : canGrow 1 [(0, 1)] [] (0, 1) = false := by decide

-- An incoming edge may grow into a unary embedded reticulation (E2).
example : canGrow 5 (fiveLeafNetwork false) [(8, 10), (10, 5)] (9, 10) = true := by decide

private def sharedPiece : Arcs :=
  [(0, 6), (6, 3), (6, 7), (7, 4), (7, 8), (8, 1), (8, 10), (9, 2), (9, 10), (10, 5)]

-- The two sources 0 and 9 belong to the same connected piece.
example : uniqueRootSource sharedPiece = false := by decide
example : (displayedAtCut 5 (fiveLeafNetwork false) 1).any (labelledIso 5 sharedPiece) = true ∧
    (displayedAtCut 5 (fiveLeafNetwork true) 1).any (labelledIso 5 sharedPiece) = true := by
  constructor <;> decide +kernel

-- Move the incoming arc of source 9 from the edge 7 → 8 to the edge 0 → 6.
example : Sequence 5 (fiveLeafNetwork false) (fiveLeafNetwork true) 2 := by
  apply Sequence.regraft (h := fiveLeafNetwork false) (w := 0)
  · exact Sequence.nil (by decide) (by decide)
  · decide
  · exact ⟨(11, 9), by decide, by decide, by decide, (0, 6), by decide, 11,
      by decide, by decide, by decide⟩

-- A triangle above two leaves loses its reticulation by deleting one arc.
example : DeletesReticulation 2 [(0, 3), (3, 4), (3, 5), (4, 1), (4, 5), (5, 2)]
    [(0, 3), (3, 1), (3, 2)] := ⟨(4, 5), by decide, by decide, by decide, by decide,
      by decide, by decide⟩

end Phylogenetics.SNPR
