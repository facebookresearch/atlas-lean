/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.RemotePoint

/-!
# Tests of the remote point problem

An output of a circuit with an output is not a remote point for a positive distance parameter,
while every word is one for a nonpositive parameter. The word `01` is a remote point, with
parameter `1/2`, of the circuit that copies its one input to two outputs. The relation of
`remotePoint` has no answer for an instance without positive stretch, and has one for every
circuit with no inputs and at least one output.
-/

namespace CSLibExtTest.Computability.Circuit.RemotePoint

open Cslib.Circuits Cslib.RangeAvoidanceWanted Cslib.RemotePointWanted

example (σ : Signature.{0}) (ι : Interpretation σ Bool) {n m : ℕ} (C : Circuit σ n (m + 1))
    (x : Fin n → Bool) {δ : ℝ} (hδ : 0 < δ) : ¬ IsRemotePoint ι δ C (C.eval ι x) := by
  intro h
  have hx := h x
  rw [hammingDist_self, Nat.cast_zero] at hx
  have : 0 < δ * ((m + 1 : ℕ) : ℝ) := by positivity
  linarith

example (σ : Signature.{0}) (ι : Interpretation σ Bool) {n m : ℕ} (C : Circuit σ n m)
    (y : Fin m → Bool) {δ : ℝ} (hδ : δ ≤ 0) : IsRemotePoint ι δ C y := fun _ =>
  (mul_nonpos_of_nonpos_of_nonneg hδ (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

-- The outputs are `00` and `11`, both at Hamming distance `1 = 1/2 · 2` from `01`.
example (σ : Signature.{0}) (ι : Interpretation σ Bool) :
    IsRemotePoint ι (1 / 2) (Circuit.wiring σ (fun _ : Fin 2 => (0 : Fin 1))) ![false, true] := by
  intro x
  have h : hammingDist ![false, true]
      ((Circuit.wiring σ (fun _ : Fin 2 => (0 : Fin 1))).eval ι x) = 1 := by
    rw [Circuit.eval_wiring]
    change hammingDist ![false, true] (fun _ => x 0) = 1
    generalize x 0 = b
    cases b <;> decide
  rw [h]
  norm_num

example (σ : Signature.{0}) (ι : Interpretation σ Bool) (𝒞 : CircuitClass σ) {δ : ℝ}
    (hδpos : 0 < δ) (hδlt : δ < 1 / 2) (I : AvoidInstance σ) (hI : I.m ≤ I.n)
    (y : Fin I.m → Bool) : ¬ (remotePoint ι 𝒞 δ hδpos hδlt).1 I y := fun h =>
  absurd (((remotePoint ι 𝒞 δ hδpos hδlt).2.1 I y).1 h).1 (not_lt.mpr hI)

-- The second clause, for the class of all circuits and an instance with no inputs.
example (σ : Signature.{0}) (ι : Interpretation σ Bool) {m : ℕ} (C : Circuit σ 0 (m + 1))
    {δ : ℝ} (hδpos : 0 < δ) (hδlt : δ < 1 / 2) : ∃ y, IsRemotePoint ι δ C y := by
  have hclass : OutputsIn ι (fun _ _ => Set.univ) C := fun j =>
    ⟨C.comapOutputs (fun _ => j), Set.mem_univ _, fun _ => rfl⟩
  obtain ⟨y, hy⟩ :=
    (remotePoint ι (fun _ _ => Set.univ) δ hδpos hδlt).2.2 ⟨0, m + 1, C⟩ hclass (by simp)
  exact ⟨y, (((remotePoint ι (fun _ _ => Set.univ) δ hδpos hδlt).2.1 _ y).1 hy).2.2⟩

end CSLibExtTest.Computability.Circuit.RemotePoint
