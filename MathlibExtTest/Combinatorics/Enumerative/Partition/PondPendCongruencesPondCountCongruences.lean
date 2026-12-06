/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountCongruences

open MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountCongruences

-- All three congruences at `n = 2`: `pond(8)` is even, `pond(80)` is divisible by 3 and
-- `pond(7)` is divisible by 4.
example : 2 ∣ pondCount 8 ∧ 3 ∣ pondCount 80 ∧ 4 ∣ pondCount 7 := by
  obtain ⟨h2, h3, h4⟩ := pondCount_congruences 2
  exact ⟨Nat.modEq_zero_iff_dvd.mp h2, Nat.modEq_zero_iff_dvd.mp h3,
    Nat.modEq_zero_iff_dvd.mp h4⟩

-- Combining the congruences modulo 2 and modulo 4: `pond(m)` is even whenever `3 ∤ m`.
example (m : ℕ) (hm : ¬ 3 ∣ m) : 2 ∣ pondCount m := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, m = 3 * n + 1 ∨ m = 3 * n + 2 := ⟨m / 3, by omega⟩
  · exact dvd_trans ⟨2, rfl⟩ (Nat.modEq_zero_iff_dvd.mp (pondCount_congruences n).2.2)
  · exact Nat.modEq_zero_iff_dvd.mp (pondCount_congruences n).1

-- The congruence modulo 3 holds on the whole residue class of `26` modulo `27`.
example (m : ℕ) (hm : m % 27 = 26) : pondCount m % 3 = 0 := by
  have h := (pondCount_congruences (m / 27)).2.1
  rwa [show 27 * (m / 27) + 26 = m by omega] at h

-- The congruence modulo 4 on the residue class of `1` modulo `3`, as a statement in `ZMod 4`.
example (m : ℕ) (hm : m % 3 = 1) : (pondCount m : ZMod 4) = 0 := by
  have h := (pondCount_congruences (m / 3)).2.2
  rw [show 3 * (m / 3) + 1 = m by omega] at h
  simpa using (ZMod.natCast_eq_natCast_iff _ 0 4).mpr h

end MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesPondCountCongruences
