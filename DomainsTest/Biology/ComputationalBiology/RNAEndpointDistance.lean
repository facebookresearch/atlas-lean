/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.RNAEndpointDistance

/-! # Boundary checks for stack lengths and endpoint distance -/

@[expose] public section

namespace DomainsTest.Biology.ComputationalBiology.RNAEndpointDistance

open Domains.Biology.ComputationalBiology.RNAEndpointDistance
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction

private abbrev outer : Finset (ℕ × ℕ) := {(0, 3)}
private noncomputable abbrev sample := structures (fun _ _ : Unit => True) 1 (List.replicate 4 ())

example : outer ∈ sample := by
  apply (mem_structures (fun _ _ : Unit => True) 1 (List.replicate 4 ()) _).2
  constructor <;> simp [outer]

example : {(0, 1)} ∉ sample := by
  intro h
  have bad := ((mem_structures (fun _ _ : Unit => True) 1 (List.replicate 4 ()) _).1 h).loop (0, 1) (by simp)
  exact (by decide : ¬ ((0 : ℕ) + 1 < 1)) bad

example : {(0, 2), (1, 3)} ∉ sample := by
  intro h
  have bad := ((mem_structures (fun _ _ : Unit => True) 1 (List.replicate 4 ()) _).1 h).noncrossing (0, 2) (by simp) (1, 3) (by simp)
  exact bad (by decide)

example : {(0, 2), (0, 3)} ∉ sample := by
  intro h
  have bad := ((mem_structures (fun _ _ : Unit => True) 1 (List.replicate 4 ()) _).1 h).disjoint (0, 2) (by simp) (0, 3) (by simp) (by decide)
  exact bad.1 rfl

example : distance 4 outer = 1 := by
  apply SimpleGraph.dist_eq_one_iff_adj.mpr
  apply Or.inr
  rw [SimpleGraph.fromRel_adj]
  decide

example : ¬ StackBound 2 outer := by unfold StackBound; decide +kernel
example : StackBound 2 {(0, 4), (1, 3)} := by unfold StackBound; decide +kernel
example : ¬ StackBound 3 {(0, 4), (1, 3)} := by unfold StackBound; decide +kernel
example (r d : ℕ) : count r 0 d = 0 := count_zero _ _
example (A : Finset (ℕ × ℕ)) : distance 1 A = 0 := distance_one A
example : total 1 5 = 8 := by rw [total_one]; decide +kernel

example (r n : ℕ) : PowerSeries.coeff n (totalSeries r) = (total r n : ℝ) := by
  simp [totalSeries]

example (r : ℕ) (u : ℝ) : PowerSeries.coeff 0 (distanceSeries r u) = 0 := by
  simp [distanceSeries]

example (d : ℕ) : frequency 0 d = 0 := by simp [frequency]

end DomainsTest.Biology.ComputationalBiology.RNAEndpointDistance
