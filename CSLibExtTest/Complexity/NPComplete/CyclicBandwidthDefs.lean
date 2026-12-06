/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CyclicBandwidthDefs

namespace MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth

open Bandwidth (BandwidthInstance)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BandwidthInstance) :
    cyclicBandwidthDec (bitEncode i) = true ↔ WellFormed i ∧ CyclicBandwidthFeasible i := by
  simp [cyclicBandwidthDec, bitDecode_bitEncode]

/-- `cyclicDist` measures around the cycle: on `4` positions, `0` and `3` are adjacent while `0`
and `2` are opposite. -/
example : cyclicDist 4 0 3 = 1 ∧ cyclicDist 4 0 2 = 2 ∧ cyclicDist 3 0 2 = 1 := by decide

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev triangle (K : ℕ) : BandwidthInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The complete graph `K_4` with bound `1`. -/
private abbrev k4 : BandwidthInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], 1)

/-- Around a cycle of three positions every two positions are adjacent, so the triangle has
cyclic bandwidth `1`. -/
private theorem triangle_feasible (K : ℕ) (hK : 1 ≤ K) : CyclicBandwidthFeasible (triangle K) := by
  have h1 : CyclicBandwidthFeasible (triangle 1) := ⟨[0, 1, 2], by decide, by decide⟩
  obtain ⟨p, hp, h⟩ := h1
  exact ⟨p, hp, fun e he => (h e he).trans hK⟩

/-- The decision problem accepts the triangle with bound `1`. -/
example : cyclicBandwidthDec (bitEncode (triangle 1)) = true := by
  have hw : WellFormed (triangle 1) := by unfold WellFormed Bandwidth.WellFormed; decide
  simp [cyclicBandwidthDec, bitDecode_bitEncode, hw, triangle_feasible 1 le_rfl]

/-- Along a line, the same order stretches the edge `0 - 2` to length `2`: the cyclic bound is
smaller than the linear one. -/
example : Nat.dist ([0, 1, 2].idxOf 0) ([0, 1, 2].idxOf 2) = 2 := by decide

/-- Some two vertices of `K_4` sit at opposite positions of the cycle, at distance `2`. -/
private theorem k4_infeasible : ¬ CyclicBandwidthFeasible k4 := by
  rintro ⟨perm, hp, h⟩
  have hlen : perm.length = 4 := by simpa using hp.length_eq
  have hnd : perm.Nodup := hp.nodup_iff.mpr (List.nodup_range)
  have hmem : ∀ x ∈ perm, x < 4 := fun x hx => by simpa using hp.subset hx
  match perm, hlen, hnd, hmem, h with
  | [a, b, c, d], _, hnd, hmem, h =>
    have ha := hmem a (by simp)
    have hc := hmem c (by simp)
    have hac : a ≠ c := by
      intro e; subst e; simp at hnd
    have hbc : b ≠ c := by
      intro e; subst e; simp at hnd
    have ia : [a, b, c, d].idxOf a = 0 := by simp
    have ic : [a, b, c, d].idxOf c = 2 := by
      simp [hac, hbc]
    have edge : ∀ x y : Fin 4, x ≠ y →
        ((x : ℕ), (y : ℕ)) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] ∨
          ((y : ℕ), (x : ℕ)) ∈ [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] := by
      decide
    rcases edge ⟨a, ha⟩ ⟨c, hc⟩ (fun e => hac (congrArg Fin.val e)) with he | he
    · have := h _ he
      simp only [ia, ic] at this
      exact absurd this (by decide)
    · have := h _ he
      simp only [ia, ic] at this
      exact absurd this (by decide)

/-- The decision problem rejects the well-formed `K_4` with bound `1`. -/
example : WellFormed k4 ∧ cyclicBandwidthDec (bitEncode k4) = false := by
  refine ⟨by unfold WellFormed Bandwidth.WellFormed; decide, ?_⟩
  simp [cyclicBandwidthDec, bitDecode_bitEncode, k4_infeasible]

/-- Well-formedness requires `K ≤ n`: the triangle is feasible with bound `4` but malformed. -/
example : CyclicBandwidthFeasible (triangle 4) ∧ ¬ WellFormed (triangle 4) :=
  ⟨triangle_feasible 4 (by decide), by unfold WellFormed Bandwidth.WellFormed; decide⟩

/-- Well-formedness requires `0 < K`: one vertex is feasible with bound `0` but malformed. -/
example : CyclicBandwidthFeasible ((1, [], 0) : BandwidthInstance) ∧
    ¬ WellFormed ((1, [], 0) : BandwidthInstance) :=
  ⟨⟨[0], by decide, by simp⟩, by unfold WellFormed Bandwidth.WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : cyclicBandwidthDec [true] = false := by
  have h : bitDecode (α := BandwidthInstance) [true] = none := rfl
  simp [cyclicBandwidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.CyclicBandwidth
