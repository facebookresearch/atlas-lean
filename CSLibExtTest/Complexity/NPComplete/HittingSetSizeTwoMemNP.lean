/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.HittingSetSizeTwoMemNP

/-!
# HITTING SET with subsets of size at most 2: NP membership tests

The tests decide an instance whose two pairs share an element, an instance whose two disjoint
pairs need more elements than `K` allows, and an instance whose subset lists an element twice,
and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.HittingSetSizeTwoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HittingSet (HittingSetInstance)
open MetaMathlibExt.Complexity.NPComplete.HittingSetSizeTwo

-- The pairs `{0, 1}` and `{1, 2}` of `{0, 1, 2}` are both hit by `{1}`.
private abbrev shared : HittingSetInstance := (3, [[0, 1], [1, 2]], 1)

private theorem shared_accepted : hittingSetSizeTwoDec (bitEncode shared) = true := by
  classical
  simp only [hittingSetSizeTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed MetaMathlibExt.Complexity.NPComplete.HittingSet.WellFormed; decide,
    {1}, by decide, ?_⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact ⟨1, by simp, by simp⟩

-- The disjoint pairs `{0, 1}` and `{2, 3}` of `{0, 1, 2, 3}` cannot both be hit by one element.
private abbrev disjoint : HittingSetInstance := (4, [[0, 1], [2, 3]], 1)

private theorem disjoint_rejected : hittingSetSizeTwoDec (bitEncode disjoint) = false := by
  classical
  simp only [hittingSetSizeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S', hcard, hhit⟩
  change S'.card ≤ 1 at hcard
  obtain ⟨x, hx, hx0⟩ := hhit [0, 1] (by simp)
  obtain ⟨y, hy, hy1⟩ := hhit [2, 3] (by simp)
  have hxy : x ≠ y := by
    rintro rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx0 hy1
    omega
  have hsub : ({x, y} : Finset (Fin 4)) ⊆ S' := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hxy] at this
  omega

-- A subset that lists the element `0` twice makes the instance malformed.
private abbrev repeated : HittingSetInstance := (2, [[0, 0]], 1)

private theorem repeated_rejected : hittingSetSizeTwoDec (bitEncode repeated) = false := by
  classical
  simp only [hittingSetSizeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨hC, -⟩, -⟩, -⟩
  exact absurd (hC [0, 0] (by simp)).1 (by decide)

-- The verifier accepts a short certificate for the yes-instance and rejects every short
-- certificate for the two no-instances.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode shared).length ∧
      R (bitEncode shared, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode disjoint).length →
      R (bitEncode disjoint, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode repeated).length →
      R (bitEncode repeated, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := hittingSetSizeTwo_mem_NP
  have hrej : ∀ x, hittingSetSizeTwoDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp shared_accepted, hrej _ disjoint_rejected, hrej _ repeated_rejected⟩

end CSLibExtTest.Complexity.NPComplete.HittingSetSizeTwoMemNP
