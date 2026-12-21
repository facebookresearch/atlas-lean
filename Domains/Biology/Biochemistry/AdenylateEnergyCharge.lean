/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adenylate energy charge

The energy charge records the weighted fraction of a nonempty adenylate pool, with
weights `1`, `1 / 2`, and `0` for ATP, ADP, and AMP respectively. The bounds and pure-pool
values follow from the weights. Changing the common concentration unit does not change
the ratio. This model makes no empirical claims about a sample or organism.

## Reference

A. G. Chapman, L. Fall, and D. E. Atkinson, *Adenylate energy charge in Escherichia coli
during growth and starvation*, Journal of Bacteriology 108 (1971), 1072–1086, abstract.
<https://doi.org/10.1128/jb.108.3.1072-1086.1971>

D. E. Atkinson and G. M. Walton, *Adenosine triphosphate conservation in metabolic regulation*,
Journal of Biological Chemistry 242 (1967), 3239–3241, the paper to which the energy charge is
attributed. <https://doi.org/10.1016/S0021-9258(18)95956-9>
-/

@[expose] public section

namespace Domains.Biology.Biochemistry.AdenylateEnergyCharge

/-- **Adenylate pool.** The three total adenine nucleotide concentrations in a sample or
compartment, in one common unit. Each value sums over the chemical forms of that nucleotide.
All three concentrations are nonnegative, and their sum is positive. -/
structure AdenylatePool where
  /-- Total ATP concentration. -/
  atp : ℝ
  /-- Total ADP concentration. -/
  adp : ℝ
  /-- Total AMP concentration. -/
  amp : ℝ
  atp_nonneg : 0 ≤ atp
  adp_nonneg : 0 ≤ adp
  amp_nonneg : 0 ≤ amp
  total_pos : 0 < atp + adp + amp

namespace AdenylatePool

/-- The dimensionless charge `(ATP + ADP / 2) / (ATP + ADP + AMP)` of a nonempty
adenylate pool. It uses no phosphate or Gibbs energy input. -/
noncomputable def energyCharge (p : AdenylatePool) : ℝ :=
  (p.atp + p.adp / 2) / (p.atp + p.adp + p.amp)

/-- Adenylate energy charge is nonnegative. -/
theorem energyCharge_nonneg (p : AdenylatePool) : 0 ≤ p.energyCharge :=
  div_nonneg (add_nonneg p.atp_nonneg (div_nonneg p.adp_nonneg (by norm_num))) p.total_pos.le

/-- Adenylate energy charge is at most one. -/
theorem energyCharge_le_one (p : AdenylatePool) : p.energyCharge ≤ 1 := by
  unfold energyCharge
  exact (div_le_iff₀ p.total_pos).2 (by linarith [p.adp_nonneg, p.amp_nonneg])

/-- Charge zero characterizes a pure AMP pool. -/
theorem energyCharge_eq_zero_iff (p : AdenylatePool) :
    p.energyCharge = 0 ↔ p.atp = 0 ∧ p.adp = 0 := by
  rw [energyCharge, div_eq_iff p.total_pos.ne', zero_mul]
  constructor
  · intro h
    exact ⟨by linarith [p.atp_nonneg, p.adp_nonneg], by linarith [p.atp_nonneg, p.adp_nonneg]⟩
  · rintro ⟨ha, hd⟩
    simp [ha, hd]

/-- Charge one half occurs exactly when ATP and AMP have equal concentrations.
In particular, a pure ADP pool has charge one half. -/
theorem energyCharge_eq_half_iff (p : AdenylatePool) :
    p.energyCharge = 1 / 2 ↔ p.atp = p.amp := by
  rw [energyCharge, div_eq_iff p.total_pos.ne']
  constructor <;> intro h <;> linarith

/-- Charge one characterizes a pure ATP pool. -/
theorem energyCharge_eq_one_iff (p : AdenylatePool) :
    p.energyCharge = 1 ↔ p.adp = 0 ∧ p.amp = 0 := by
  rw [energyCharge, div_eq_iff p.total_pos.ne', one_mul]
  constructor
  · intro h
    exact ⟨by linarith [p.adp_nonneg, p.amp_nonneg], by linarith [p.adp_nonneg, p.amp_nonneg]⟩
  · rintro ⟨hd, hm⟩
    simp [hd, hm]

/-- Rewrite all three concentrations in a new common unit using a positive factor. -/
noncomputable def rescale (p : AdenylatePool) (s : ℝ) (hs : 0 < s) : AdenylatePool where
  atp := s * p.atp
  adp := s * p.adp
  amp := s * p.amp
  atp_nonneg := mul_nonneg hs.le p.atp_nonneg
  adp_nonneg := mul_nonneg hs.le p.adp_nonneg
  amp_nonneg := mul_nonneg hs.le p.amp_nonneg
  total_pos := by simpa only [mul_add] using mul_pos hs p.total_pos

/-- Changing the common unit of concentration leaves the charge unchanged. -/
theorem energyCharge_rescale (p : AdenylatePool) (s : ℝ) (hs : 0 < s) :
    (p.rescale s hs).energyCharge = p.energyCharge := by
  change (s * p.atp + s * p.adp / 2) / (s * p.atp + s * p.adp + s * p.amp) = _
  have hnum : s * p.atp + s * p.adp / 2 = s * (p.atp + p.adp / 2) := by ring
  rw [hnum, ← mul_add s p.atp p.adp, ← mul_add]
  exact mul_div_mul_left _ _ hs.ne'

end AdenylatePool
end Domains.Biology.Biochemistry.AdenylateEnergyCharge
