/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RNASecondaryStructureStacks
public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-! Tests for the stack count of RNA secondary structures.

* `stackCount`: a run of nested adjacent pairs is one stack, a gap between nested pairs or two
  side-by-side pairs give two stacks, and a pair at position `0` starts a stack.
* The number `N_n` of stacks summed over all structures, for `m = 0` and `n = 4` and for `m = 1`
  and `n = 4, 5`, evaluated from the definitions after `structures_unit_eq`. With the numbers
  `P_n` of base pairs of the tests of `RNASecondaryStructureAsymptotics`, they satisfy
  `N_n = P_n - P_{n-2}`, the identity on which the proof of `tendsto_stacks` rests.
* `tendsto_stacks` at `m = 1`, with the denominator `2 + m - 2mα` written as `3 - 2α`.
-/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.RNASecondaryStructureStacks

open Filter Topology
open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open WantedExt.Biology.ComputationalBiology.RNASecondaryStructureAsymptoticsWanted
open Cslib.Bioinformatics.RNA.PartitionFunction

/-! ### The stack count of single structures -/

/-- Two nested adjacent pairs form one stack. -/
example : stackCount {(0, 4), (1, 3)} = 1 := by decide

/-- Three nested adjacent pairs form one stack. -/
example : stackCount {(0, 5), (1, 4), (2, 3)} = 1 := by decide

/-- Nested pairs that are not adjacent form two stacks. -/
example : stackCount {(0, 5), (2, 3)} = 2 := by decide

/-- Two pairs side by side form two stacks. -/
example : stackCount {(0, 2), (3, 5)} = 2 := by decide

/-- A pair at position `0` starts a stack. -/
example : stackCount {(0, 3)} = 1 := by decide

/-! ### Stacks summed over all structures -/

/-- `N_4 = 9` for `m = 0`; the numbers of base pairs are `P_4 = 10` and `P_2 = 1`. -/
example : ∑ P ∈ structs 0 4, stackCount P = 9 := by
  rw [structs, structures_unit_eq]
  decide

/-- `N_4 = 3` for `m = 1`; the numbers of base pairs are `P_4 = 3` and `P_2 = 0`. -/
example : ∑ P ∈ structs 1 4, stackCount P = 3 := by
  rw [structs, structures_unit_eq]
  decide

/-- `N_5 = 7` and `P_5 = 8` for `m = 1`, with `P_3 = 1`. -/
example : ∑ P ∈ structs 1 5, stackCount P = 7 ∧ ∑ P ∈ structs 1 5, P.card = 8 := by
  rw [structs, structures_unit_eq]
  decide

/-! ### The limit -/

/-- For `m = 1` the average number of stacks per point tends to
`(1 - α)²(1 + α) / (3 - 2α)` with `α = alpha 1`. -/
example : Tendsto (fun n : ℕ => total 1 n stackCount / S 1 n / n) atTop
    (𝓝 ((1 - alpha 1) ^ 2 * (1 + alpha 1) / (3 - 2 * alpha 1))) := by
  have h := tendsto_stacks 1
  norm_num at h ⊢
  convert h using 3

end DomainsTest.Biology.ComputationalBiology.RNASecondaryStructureStacks
