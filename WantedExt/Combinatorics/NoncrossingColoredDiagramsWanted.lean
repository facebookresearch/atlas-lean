/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.NoncrossingColoredDiagrams
import Batteries.Util.ProofWanted

/-!
# Enumeration and induction classes of noncrossing colored diagrams

Source: Bethany Marsh and Sibylle Schroll, *A circular order on edge-coloured trees and RNA
m-diagrams*, Adv. in Appl. Math. 54 (2014), 11–26,
[doi:10.1016/j.aam.2013.09.009](https://doi.org/10.1016/j.aam.2013.09.009);
[arXiv:1010.3763](https://arxiv.org/abs/1010.3763), §§2–4.
-/

namespace NoncrossingColoredDiagrams

/-- **Enumeration and induction classes.** For `k ≥ 1` and `m ≥ 3`, connected noncrossing
`m`-diagrams on `k` blocks, vertex-rooted colored trees up to isomorphism, labeled trees of
descending circular order, and face-rooted colored angulations up to rotation are successively
in bijection. The labeled trees with descending circular order `(k k−1 ⋯ 1)` have the diagram
count `D`. With `n = (m − 2)k + 2`, one has `n D = m ((m − 1)k choose k − 1)` and
`n! L = m ((m − 1)k)!`, where `L` counts all labeled colored trees.

The circular order of each tree acts transitively. For each `i < j` and starting vertex, each
turn has a unique result and the right turn is reversed by the left turn on the same colors
at that vertex. Two trees are induction equivalent exactly when their circular orders agree;
every induction class contains a color-preserving relabeling of every tree shape.

Source: Bethany Marsh and Sibylle Schroll, *A circular order on edge-coloured trees and RNA
m-diagrams*, Adv. in Appl. Math. 54 (2014), 11–26,
[doi:10.1016/j.aam.2013.09.009](https://doi.org/10.1016/j.aam.2013.09.009);
[arXiv:1010.3763](https://arxiv.org/abs/1010.3763), §§2–4, especially Lemma 2.1, Theorems
3.1, 3.5 and 4.11, Corollaries 3.4, 3.6, 3.7, 3.9 and 4.15, and Remark 4.2. -/
theorem_wanted enumeration_and_induction_classes (k m : ℕ) (hk : 1 ≤ k) (hm : 3 ≤ m) :
    (Nonempty (Diagram k m ≃ RootedTree k m) ∧
      Nonempty (RootedTree k m ≃ DescendingTree k m) ∧
      Nonempty (DescendingTree k m ≃ RootedAngulation k m)) ∧
    polygonSize k m * Nat.card (Diagram k m) = m * Nat.choose ((m - 1) * k) (k - 1) ∧
    (polygonSize k m).factorial * Nat.card (ColoredTree k m) = m * ((m - 1) * k).factorial ∧
    (∀ (T : ColoredTree k m) (x y : Fin k), ∃ t : ℕ, (T.circularOrder ^ t) x = y) ∧
    (∀ (T : ColoredTree k m) (i j : Fin m) (a : Fin k), i < j →
      (∀ dir, ∃! U : ColoredTree k m, T.toColorMatchings.TurnsTo U.toColorMatchings dir i j a) ∧
      (∀ U : ColoredTree k m, T.toColorMatchings.TurnsTo U.toColorMatchings .right i j a ↔
        U.toColorMatchings.TurnsTo T.toColorMatchings .left i j a)) ∧
    (∀ T U : ColoredTree k m, T.InductionEquivalent U ↔ T.circularOrder = U.circularOrder) ∧
    ∀ T S : ColoredTree k m, ∃ U, T.InductionEquivalent U ∧ ∃ p, U.Respects S p

end NoncrossingColoredDiagrams
