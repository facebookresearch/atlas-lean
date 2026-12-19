/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.SPRDuplicationLossEval

/-!
# Three-taxon SPR scores

Prune `R` from `(R,(A,B))`. The three targets in the remaining tree are its root, `A` and
`B`. In the complete gene tree `((R,A),B)`, the left fork has a red and a green child.
-/

@[expose] public section

namespace Phylogenetics.Reconciliation

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)
open MathlibExt.Biology.Phylogenetics.TreeCount.PlaneTree (leaf node)

private def red : PlaneTree Nat := leaf 0
private def a : PlaneTree Nat := leaf 1
private def b : PlaneTree Nat := leaf 2
private def aboveRoot := node red (node a b)
private def aboveA := node (node red a) b
private def aboveB := node a (node red b)
private def gene := node (node red a) b

private def duplicationLoss? (s g : PlaneTree Nat) : Option (Nat × Nat) :=
  (scoreAt? s g []).map fun (d, l, _) => (d, l)

private def localLoss? (s g : PlaneTree Nat) (p : List Bool) : Option Nat :=
  (scoreAt? s g p).map fun (_, _, k) => k

-- The total duplication-plus-loss costs of the three regrafts are 4, 0 and 4.
example : [aboveRoot, aboveA, aboveB].map (duplicationLoss? · gene) =
    [some (1, 3), some (0, 0), some (1, 3)] := by decide

-- Addresses here are relative to the green root u. The ancestor relation is reverse prefix.
private def leNode (p q : List Bool) : Bool := q.isPrefixOf p
private def ltNode (p q : List Bool) : Bool := leNode p q && p != q

-- Here a' = A, x = B and pa(x) = u. Neither of the first two strict tests of Lemma 8(1) holds.
-- Compute both species trees by inserting R above the indicated address of the same remainder.
example : let u : List Bool := []; let x := [true]; let green := [false]; let pa := x.dropLast
    pa = u ∧ ¬ (ltNode x green = true) ∧
      ¬ ((leNode green x && ltNode x u) = true) ∧
      ¬ ((leNode green pa && ltNode pa u && !(leNode green x && ltNode x u)) = true) ∧
      regraftAt? red pa (node a b) = some aboveRoot ∧
      regraftAt? red x (node a b) = some aboveB := by decide

-- The loss is 1 at both placements, not 1 at the parent and 2 at B.
example : localLoss? aboveRoot gene [false] = some 1 ∧
    localLoss? aboveB gene [false] = some 1 ∧
    localLoss? aboveB gene [false] ≠ (localLoss? aboveRoot gene [false]).map (· + 1) := by decide

-- Restricting to a gene with just A and B suppresses the red branch at either placement.
example : localLoss? aboveRoot (node a b) [] = some 0 ∧
    localLoss? aboveB (node a b) [] = some 0 := by decide

-- Repeated labels whose images coincide are a duplication with zero losses.
example : duplicationLoss? aboveRoot (node a a) = some (1, 0) := by decide

-- Absent labels and invalid gene addresses do not silently score zero.
example : duplicationLoss? aboveRoot (node a (leaf 3)) = none ∧
    localLoss? aboveRoot gene [true, false] = none := by decide

end Phylogenetics.Reconciliation
