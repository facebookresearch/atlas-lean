/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage

/-!
# The hybrid lemma, adjacent-index form

For games `H 0, H 1, …` and a number of steps `m ≥ 1`, some adjacent pair `H i`, `H (i + 1)` with
`i < m` has distinguishing advantage at least `1/m` of the end-to-end advantage between `H 0` and
`H m`:

`∃ i < m, advantage (H 0) (H m) / m ≤ advantage (H i) (H (i + 1))`.

This is the existence clause of the hybrid argument. It follows by finite averaging from the
telescoping bound `advantage_le_sum`, or from the hybrid step `advantage_hybrid_uniform` together
with the triangle inequality. The hypothesis `0 < m` is needed: no index lies below `0`.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

/-- **Hybrid argument, adjacent-index form.** Among `m ≥ 1` steps from `H 0` to `H m`, some
adjacent pair `H i`, `H (i + 1)` with `i < m` has distinguishing advantage at least `1/m` of the
advantage between `H 0` and `H m`. -/
theorem exists_advantage_div_le_advantage (H : ℕ → PMF Bool) {m : ℕ} (hm : 0 < m) :
    ∃ i < m, advantage (H 0) (H m) / m ≤ advantage (H i) (H (i + 1)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hm
  have hsum : advantage (H 0) (H m)
      ≤ ∑ i ∈ Finset.range m, advantage (H i) (H (i + 1)) :=
    advantage_le_sum H m
  have hconst : ∑ _i ∈ Finset.range m, (advantage (H 0) (H m) / m)
      = advantage (H 0) (H m) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.mpr hm⟩
    (hconst.le.trans hsum)
  exact ⟨i, Finset.mem_range.mp hi, hle⟩

end Cslib.Crypto.Framework
