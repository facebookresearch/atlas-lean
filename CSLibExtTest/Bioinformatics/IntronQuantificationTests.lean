/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.IntronQuantification

/-! # Boundary cases for pooled filtering and raw intron excision proportions -/

set_option autoImplicit false

namespace Cslib.Bioinformatics.IntronClusters.Tests

private def joined : Finset (ℕ × ℕ) := {(1, 7), (1, 8)}

-- Both thresholds are attained by (1,7): 30 reads out of 30,000, not strictly more.
example : filteredClusters {} (fun (_ : Unit) j ↦ if j.2 = 7 then 30 else 29970) joined =
    {joined} := by decide +kernel

-- Removing the intron with count 1 first would incorrectly rescue the one with count 30.
-- The fractional threshold uses the original total 30,001 for all four introns.
example : filteredClusters {} (fun (_ : Unit) j ↦ match j.2 with
    | 7 => 1 | 8 => 30 | 9 => 14970 | _ => 15000) {(1, 7), (1, 8), (1, 9), (1, 10)} =
    {({(1, 9), (1, 10)} : Finset (ℕ × ℕ))} := by decide +kernel

private def chain : Finset (ℕ × ℕ) := {(1, 7), (2, 7), (2, 8), (3, 8), (3, 9)}
private def leftPair : Finset (ℕ × ℕ) := {(1, 7), (2, 7)}
private def rightPair : Finset (ℕ × ℕ) := {(3, 8), (3, 9)}

-- All five begin in one component. Removing its middle intron leaves two retained pairs.
example : clusterIntrons chain = {chain} ∧
    filteredClusters {} (fun (_ : Unit) j ↦ if j = (2, 8) then 29 else 30) chain =
      {leftPair, rightPair} := by decide +kernel

-- Detect newly isolated survivors in the same round, not only on the next threshold comparison.
example : filterRound {} (fun j ↦ if j = (2, 7) then 1 else 40)
    {(1, 7), (2, 7), (2, 8)} = ∅ := by decide +kernel

-- At the zero cardinality bound the empty input needs no pass. A changing pass on a
-- singleton reaches the empty fixed point, even with abundant support.
example : filterIntrons {} (fun _ : ℕ × ℕ ↦ 40) 0 ∅ = ∅ ∧
    filterRound {} (fun _ : ℕ × ℕ ↦ 40) ∅ = ∅ ∧
    filterIntrons {} (fun _ : ℕ × ℕ ↦ 40) 1 {(1, 7)} = ∅ := by decide +kernel

-- Counts in another component of the same input must not enter the denominator.
example : filteredClusters {} (fun (_ : Unit) j ↦ if j.1 = 1 then 30 else 30000)
    {(1, 7), (1, 8), (3, 9), (3, 10)} = {joined, {(3, 9), (3, 10)}} := by decide +kernel

-- Neither nonzero sample supplies 30 reads per intron by itself. Pooling retains the pair.
private def rows (i : Fin 3) (_ : ℕ × ℕ) : ℕ := if i = 2 then 0 else 15

private def retainedPair : filteredClusters {} rows joined := ⟨joined, by decide +kernel⟩

-- The output retains the zero-count row. It has no shares, whereas both positive rows have
-- total 30 and equal shares. No sample is dropped to manufacture a positive denominator.
example : (∀ j, (quantify {} rows joined retainedPair 2).count j = 0) ∧
    (quantify {} rows joined retainedPair 2).total = 0 ∧
    (quantify {} rows joined retainedPair 2).proportions = none := by decide +kernel

example : ∀ i : Fin 3, i ≠ 2 →
    (quantify {} rows joined retainedPair i).total = 30 ∧
    (quantify {} rows joined retainedPair i).proportions = some (fun _ ↦ 1 / 2) := by decide +kernel

-- With unequal counts the shares follow the intron labels and the sample's own denominator;
-- they are neither uniform over a cluster nor normalized over the pooled study.
private def uneven (i : Bool) (j : ℕ × ℕ) : ℕ :=
  if i then 30 else if j.2 = 7 then 10 else 30

private def unevenPair : filteredClusters {} uneven joined := ⟨joined, by decide +kernel⟩

example : (quantify {} uneven joined unevenPair false).total = 40 ∧
    (quantify {} uneven joined unevenPair false).proportions =
      some (fun j ↦ if j.val.2 = 7 then 1 / 4 else 3 / 4) := by decide +kernel

-- The six introns at donor 1 and the pair at donor 2 are internally complete and have no
-- cross-component edge, even though their genomic intervals overlap. All eight survive.
private def denseSix : Finset (ℕ × ℕ) := {(1, 20), (1, 21), (1, 22), (1, 23), (1, 24), (1, 25)}
private def otherPair : Finset (ℕ × ℕ) := {(2, 100), (2, 101)}

example : filteredClusters {} (fun (_ : Unit) _ ↦ 40) (denseSix ∪ otherPair) =
    {denseSix, otherPair} := by decide +kernel

end Cslib.Bioinformatics.IntronClusters.Tests
