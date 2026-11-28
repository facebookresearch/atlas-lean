/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import MathlibExt.Algebra.AffineRecurrence
import Mathlib.Tactic.NormNum

/-!
# Affine recurrences by the size of the multiplier

For real `a` and `d`, suppose `b (t + 1) = a * b t + d` at every natural time `t`.
At `a = 1` the sequence has linear drift and converges in `ℝ` exactly when `d = 0`.
When `a ≠ 1`, the error from the unique fixed point is geometric, so starting there
makes the sequence constant. If `1 < |a|` and the initial term is not the fixed
point, the absolute error tends to infinity. At `a = -1` the even and odd terms
are `b 0` and `d - b 0`.
The stable case `|a| < 1` is treated in `GovernmentDebtConvergence`.

## References

* ATLAS, “Affine recurrences by the size of the multiplier”, statement and proof paragraphs.
* The closed forms used here are `IsAffineRecurrence.eq_add_nsmul_of_one` and
  `IsAffineRecurrence.eq_fixedPoint_add` in `MathlibExt.Algebra.AffineRecurrence`.
-/

@[expose] public section

open Filter Topology
open MathlibExt.AffineRecurrence

namespace MathlibExt.Economics.Macro.GovernmentDebtConvergence

/-- **Affine recurrences by the size of the multiplier.** Let `a, d : ℝ` and let `b : ℕ → ℝ`
satisfy `b (t + 1) = a * b t + d` for every `t`, starting at `b 0`.

* If `a = 1`, then `b t = b 0 + (t : ℝ) * d` for every `t`, and `b` has a real limit
  exactly when `d = 0`.
* If `a ≠ 1`, then `bStar = d / (1 - a)` is the unique fixed point of `x ↦ a * x + d`.
  For every `t`, `b t - bStar = a ^ t * (b 0 - bStar)`. If `b 0 = bStar`, every
  term equals `bStar`; if `1 < |a|` and `b 0 ≠ bStar`, then `|b t - bStar|` tends
  to positive infinity. The fixed-point quotient is used only when `a ≠ 1`.
* If `a = -1`, then `b (2 * t) = b 0` and `b (2 * t + 1) = d - b 0` for every `t`.
  These two values coincide when `b 0 = d / 2`.

Source: ATLAS, “Affine recurrences by the size of the multiplier”, statement and proof
paragraphs. -/
theorem affineRecurrence_by_multiplier {a d : ℝ} {b : ℕ → ℝ}
    (hb : IsAffineRecurrence a d b) :
    (a = 1 → (∀ t, b t = b 0 + (t : ℝ) * d) ∧ ((∃ L, Tendsto b atTop (𝓝 L)) ↔ d = 0)) ∧
    (a ≠ 1 →
      let bStar := d / (1 - a)
      (∀ x : ℝ, x = a * x + d ↔ x = bStar) ∧
        (∀ t, b t - bStar = a ^ t * (b 0 - bStar)) ∧
        (b 0 = bStar → ∀ t, b t = bStar) ∧
        (1 < |a| → b 0 ≠ bStar → Tendsto (fun t => |b t - bStar|) atTop atTop)) ∧
    (a = -1 → ∀ t, b (2 * t) = b 0 ∧ b (2 * t + 1) = d - b 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    subst a
    have hlinear := hb.eq_add_nsmul_of_one
    refine ⟨hlinear, ?_⟩
    constructor
    · rintro ⟨L, hL⟩
      have hstep (t : ℕ) : b (t + 1) = b t + d := by
        rw [hlinear (t + 1), hlinear t, Nat.cast_add, Nat.cast_one]
        ring
      have hshift : Tendsto (fun t => b (t + 1)) atTop (𝓝 L) :=
        hL.comp (tendsto_add_atTop_nat 1)
      have hshift' : Tendsto (fun t => b (t + 1)) atTop (𝓝 (L + d)) :=
        (hL.add_const d).congr fun t => (hstep t).symm
      apply add_left_cancel (a := L)
      rw [add_zero]
      exact tendsto_nhds_unique hshift' hshift
    · intro hd
      refine ⟨b 0, tendsto_const_nhds.congr fun t => ?_⟩
      simp [hlinear t, hd]
  · intro ha
    have hden : 1 - a ≠ 0 := sub_ne_zero.mpr ha.symm
    have herr (t : ℕ) : b t - d / (1 - a) = a ^ t * (b 0 - d / (1 - a)) := by
      rw [hb.eq_fixedPoint_add ha t, add_sub_cancel_left]
    refine ⟨?_, herr, ?_, ?_⟩
    · intro x
      rw [eq_div_iff hden, mul_sub, mul_one, mul_comm x a, sub_eq_iff_eq_add, add_comm d]
    · intro h0 t
      simpa only [h0, sub_self, mul_zero, sub_eq_zero] using herr t
    · intro hlarge h0
      have hpos : 0 < |b 0 - d / (1 - a)| := abs_pos.mpr (sub_ne_zero.mpr h0)
      exact ((tendsto_pow_atTop_atTop_of_one_lt hlarge).atTop_mul_const hpos).congr fun t => by
        rw [herr t, abs_mul, abs_pow]
  · intro ha t
    subst a
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    have heven : (-1 : ℝ) ^ (2 * t) = 1 := by
      rw [pow_mul]
      norm_num
    constructor
    · rw [hb.eq_fixedPoint_add hne (2 * t), heven, one_mul]
      ring
    · rw [hb.eq_fixedPoint_add hne (2 * t + 1), pow_succ, heven,
        show (1 : ℝ) - (-1) = 2 by norm_num]
      ring

end MathlibExt.Economics.Macro.GovernmentDebtConvergence
