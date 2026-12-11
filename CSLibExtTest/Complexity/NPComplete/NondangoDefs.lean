/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.NondangoDefs

namespace MetaMathlibExt.Complexity.NPComplete.Nondango

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : NondangoInstance) :
    nondangoDec (bitEncode i) = true ↔ WellFormed i ∧ NondangoFeasible i := by
  simp [nondangoDec, bitDecode_bitEncode]

/-- In a `1 × 1` grid no three cells are consecutive. -/
private theorem no_consecutive {i : NondangoInstance} (hr : rows i = 1) (hc : cols i = 1)
    (p q s : Cell i) : ¬ Consecutive p q s := by
  have := p.1.isLt; have := p.2.isLt; have := q.1.isLt; have := q.2.isLt
  have := s.1.isLt; have := s.2.isLt
  unfold Consecutive
  omega

/-- The one region of a `1 × 1` grid is connected. -/
private theorem one_connected {i : NondangoInstance} (hr : rows i = 1) (hc : cols i = 1)
    (k : ℕ) (h : (entry i (⟨0, by omega⟩, ⟨0, by omega⟩)).1 = k) :
    ((grid (rows i) (cols i)).induce {p | (entry i p).1 = k}).Connected := by
  have e : ∀ a b : Cell i, a = b := fun a b =>
    Prod.ext (Fin.ext (by have := a.1.isLt; have := b.1.isLt; omega))
      (Fin.ext (by have := a.2.isLt; have := b.2.isLt; omega))
  have : Nonempty {p : Cell i | (entry i p).1 = k} := ⟨⟨_, h⟩⟩
  exact SimpleGraph.Connected.mk fun a b => by rw [show a = b from Subtype.ext (e a.1 b.1)]

/-- A circled `1 × 1` grid is solved by coloring its circle black. -/
private theorem one_feasible : NondangoFeasible ((1, [[(0, true)]]) : NondangoInstance) := by
  refine ⟨Set.univ, fun p _ => ?_, fun k hk => ?_, fun p q s h => absurd h
    (no_consecutive rfl rfl p q s)⟩
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    obtain rfl : a = 0 := by change a < 1 at ha; omega
    obtain rfl : b = 0 := by change b < 1 at hb; omega
    rfl
  · obtain rfl : k = 0 := by change k < 1 at hk; omega
    rw [Set.ncard_eq_one]
    refine ⟨(⟨0, by decide⟩, ⟨0, by decide⟩), Set.eq_singleton_iff_unique_mem.2 ⟨⟨trivial, rfl⟩,
      fun p _ => ?_⟩⟩
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    obtain rfl : a = 0 := by change a < 1 at ha; omega
    obtain rfl : b = 0 := by change b < 1 at hb; omega
    rfl

/-- Without a circle region `0` holds no black circle. -/
private theorem none_not_feasible :
    ¬ NondangoFeasible ((1, [[(0, false)]]) : NondangoInstance) := by
  rintro ⟨B, hB, hcount, -⟩
  have h := hcount 0 (by decide)
  rw [Set.ncard_eq_one] at h
  obtain ⟨p, hp⟩ := h
  have hmem : p ∈ {q ∈ B | (entry (1, [[(0, false)]]) q).1 = 0} := by rw [hp]; rfl
  have := hB p hmem.1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
  obtain rfl : a = 0 := by change a < 1 at ha; omega
  obtain rfl : b = 0 := by change b < 1 at hb; omega
  simp [entry] at this

/-- The decision problem accepts the circled `1 × 1` grid. -/
example : nondangoDec (bitEncode ((1, [[(0, true)]]) : NondangoInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by decide, by decide, by decide, by decide,
    fun k hk => one_connected rfl rfl k (by change k < 1 at hk; change 0 = k; omega)⟩,
    one_feasible⟩

/-- It rejects the `1 × 1` grid without a circle, a well-formed instance. -/
example : WellFormed ((1, [[(0, false)]]) : NondangoInstance) ∧
    nondangoDec (bitEncode ((1, [[(0, false)]]) : NondangoInstance)) = false :=
  ⟨⟨by decide, by decide, by decide, by decide, fun k hk => one_connected rfl rfl k
    (by change k < 1 at hk; change 0 = k; omega)⟩, by
    simp [nondangoDec, bitDecode_bitEncode, none_not_feasible]⟩

/-- It rejects a region index not below the number of regions: with no region every coloring
of no circle works, and only the region-index check rejects it. -/
example : NondangoFeasible ((0, [[(0, true)]]) : NondangoInstance) ∧
    nondangoDec (bitEncode ((0, [[(0, true)]]) : NondangoInstance)) = false := by
  have hw : ¬ WellFormed ((0, [[(0, true)]]) : NondangoInstance) := fun h =>
    absurd (h.2.2.2.1 [(0, true)] (by simp) (0, true) (by simp)) (by decide)
  exact ⟨⟨∅, fun p hp => hp.elim, fun k hk => absurd hk (by simp),
    fun p q s h => absurd h (no_consecutive rfl rfl p q s)⟩, by
    simp [nondangoDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : nondangoDec [true] = false := by
  have h : bitDecode (α := NondangoInstance) [true] = none := rfl
  simp [nondangoDec, h]

end MetaMathlibExt.Complexity.NPComplete.Nondango
