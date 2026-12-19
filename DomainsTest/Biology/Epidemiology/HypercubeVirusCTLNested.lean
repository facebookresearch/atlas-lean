/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.HypercubeVirusCTLNested
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Tests for the hypercube virus–CTL network: the susceptible sets and escape counts of
small variants, the nested escape path, and the thresholds of a uniform-cost model. -/

open Finset

namespace DomainsTest.Biology.Epidemiology.HypercubeVirusCTLNested

open Domains.Biology.Epidemiology.HypercubeVirusCTLNested

/-- The variant of `Q₃` that has escaped the first response only. -/
def v100 : Variant 3 := ![true, false, false]

/-- Its susceptible set is the last two epitopes. -/
theorem susceptible_v100 : susceptible v100 = {1, 2} := by decide

/-- It has one escape mutation. -/
theorem escapeCount_v100 : escapeCount v100 = 1 := by decide

/-- The wild type of `Q₃` is susceptible everywhere and has escaped nothing. -/
theorem wildType_three :
    susceptible (wildType 3) = Finset.univ ∧ escapeCount (wildType 3) = 0 :=
  ⟨susceptible_wildType 3, escapeCount_wildType 3⟩

/-- Its Hamming distance to `v100` is one: they are adjacent on the hypercube. -/
theorem hammingDist_wildType_v100 : hammingDist (wildType 3) v100 = 1 := by decide

/-- The susceptible set and the escapes partition the three epitopes. -/
theorem card_partition_v100 : (susceptible v100).card + escapeCount v100 = 3 :=
  card_susceptible_add_escapeCount v100

/-- The escape path of `Q₃` at step `2` has escaped the two most dominant responses. -/
theorem nestedVariant_two : nestedVariant 3 2 = ![true, true, false] := by decide

/-- Its susceptible set is the last epitope. -/
theorem susceptible_nestedVariant_two : susceptible (nestedVariant 3 2) = {2} := by decide

/-- With thresholds `s k = k` and reproduction numbers `R k = 2`, the recursion gives
`Q 0 = 1`, `Q 1 = 3`, `Q 2 = 5`. -/
theorem threshold_values :
    threshold (fun k => (k : ℝ)) (fun _ => 2) 0 = 1 ∧
      threshold (fun k => (k : ℝ)) (fun _ => 2) 1 = 3 ∧
      threshold (fun k => (k : ℝ)) (fun _ => 2) 2 = 5 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [threshold_succ]; norm_num
  · rw [threshold_succ, threshold_succ]; norm_num

/-- Those thresholds increase. -/
theorem threshold_strictMono_values :
    StrictMono (threshold (fun k => (k : ℝ)) (fun _ => 2)) :=
  threshold_strictMono (fun k => by push_cast; linarith) (fun _ => by norm_num)

/-- With thresholds `s k = k` and the **non-constant** reproduction numbers `R k = k + 1`,
the recursion gives `Q 0 = 1`, `Q 1 = 1 + 1·2 = 3`, `Q 2 = 3 + 1·3 = 6`. -/
theorem threshold_values_nonconstant :
    threshold (fun k => (k : ℝ)) (fun k => (k : ℝ) + 1) 0 = 1 ∧
      threshold (fun k => (k : ℝ)) (fun k => (k : ℝ) + 1) 1 = 3 ∧
      threshold (fun k => (k : ℝ)) (fun k => (k : ℝ) + 1) 2 = 6 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [threshold_succ]; norm_num
  · rw [threshold_succ, threshold_succ]; norm_num

/-- They increase too, since `R` is positive. -/
theorem threshold_strictMono_nonconstant :
    StrictMono (threshold (fun k => (k : ℝ)) (fun k => (k : ℝ) + 1)) :=
  threshold_strictMono (fun k => by push_cast; linarith) (fun k => by positivity)

end DomainsTest.Biology.Epidemiology.HypercubeVirusCTLNested
