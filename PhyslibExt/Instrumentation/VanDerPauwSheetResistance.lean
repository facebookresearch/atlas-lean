/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Unique sheet resistance from two van der Pauw resistances

## i. Overview

We analyze the scalar equation for the sheet resistance of a simply connected thin sample,
assuming the van der Pauw equation and two positive measured resistances. This does not derive
that equation from the four-contact boundary value problem.

## ii. Key result

`WantedExt.Physics.vanDerPauw_sheetResistance` proves existence, uniqueness, and two bounds that
are attained exactly when the measured resistances agree.

## iii. References

- K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, *Determination of topological properties of
  thin samples by the van der Pauw method*, [arXiv:1905.09775v1](https://arxiv.org/abs/1905.09775v1),
  Eq. (2), with sheet resistance `ρ/d` and `λ = ρ/(πd)`.
-/

open Filter Topology Set

namespace WantedExt.Physics

open Real

private lemma exp_neg_log_two : exp (-log 2) = 1 / 2 := by
  rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma exp_at_log_bound {R : ℝ} (hR : 0 < R) :
    exp (-π * R / (π * R / log 2)) = 1 / 2 := by
  rw [← exp_neg_log_two]
  congr 1
  field_simp [pi_pos.ne', hR.ne', (log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Let `R_A, R_B > 0` be the two four-probe resistances of the van der Pauw method for a thin
sample with four contacts in cyclic order, and let `F x = exp (-π * R_A / x) + exp (-π * R_B / x)`
for `x > 0`. Then:

1. `F` is continuous and strictly increasing on `(0, ∞)`, `F x → 0` as `x → 0⁺` and `F x → 2` as
   `x → ∞`, and there is exactly one `R_s > 0` with `F R_s = 1`, the sheet resistance of the van
   der Pauw equation;
2. every such `R_s` satisfies `R_s ≤ π * (R_A + R_B) / (2 * log 2)`, with equality if and only if
   `R_A = R_B`, and then `R_s = π * R_A / log 2`;
3. `R_s ≥ π * min R_A R_B / log 2`, with equality if and only if `R_A = R_B`.

Source: K. R. Szymański, C. J. Walczyk and J. L. Cieśliński, *Determination of topological
properties of thin samples by the van der Pauw method*, arXiv:1905.09775v1 (2019), Eq. (2) and the
definition of sheet resistance beside it. -/
public theorem vanDerPauw_sheetResistance {R_A R_B : ℝ} (hA : 0 < R_A) (hB : 0 < R_B) :
    let F : ℝ → ℝ := fun x => exp (-π * R_A / x) + exp (-π * R_B / x)
    (ContinuousOn F (Ioi 0) ∧ StrictMonoOn F (Ioi 0) ∧ Tendsto F (𝓝[>] 0) (𝓝 0) ∧
      Tendsto F atTop (𝓝 2) ∧ ∃! Rs : ℝ, 0 < Rs ∧ F Rs = 1) ∧
    (∀ Rs : ℝ, 0 < Rs → F Rs = 1 →
      Rs ≤ π * (R_A + R_B) / (2 * log 2) ∧ (Rs = π * (R_A + R_B) / (2 * log 2) ↔ R_A = R_B) ∧
        (R_A = R_B → Rs = π * R_A / log 2)) ∧
    ∀ Rs : ℝ, 0 < Rs → F Rs = 1 →
      π * min R_A R_B / log 2 ≤ Rs ∧ (Rs = π * min R_A R_B / log 2 ↔ R_A = R_B) := by
  intro F
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have hcont (R : ℝ) : ContinuousOn (fun x : ℝ => exp (-π * R / x)) (Ioi 0) :=
    continuous_exp.comp_continuousOn
      (continuousOn_const.div continuousOn_id fun _ hx => (mem_Ioi.mp hx).ne')
  have hmonoTerm {R : ℝ} (hR : 0 < R) :
      StrictMonoOn (fun x : ℝ => exp (-π * R / x)) (Ioi 0) := by
    intro x hx y _ hxy
    apply exp_lt_exp.mpr
    simpa only [neg_mul, neg_div, neg_lt_neg_iff] using
      div_lt_div_of_pos_left (mul_pos pi_pos hR) (mem_Ioi.mp hx) hxy
  have hzeroTerm {R : ℝ} (hR : 0 < R) :
      Tendsto (fun x : ℝ => exp (-π * R / x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv] using
      tendsto_exp_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg
        (mul_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) hR))
  have htopTerm (R : ℝ) : Tendsto (fun x : ℝ => exp (-π * R / x)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, exp_zero] using
      (continuous_exp.tendsto ((-π * R) * 0)).comp
        (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
          Tendsto (fun x : ℝ => (-π * R) * x⁻¹) atTop (𝓝 ((-π * R) * 0)))
  have hcontinuous : ContinuousOn F (Ioi 0) := (hcont R_A).add (hcont R_B)
  have hmono : StrictMonoOn F (Ioi 0) := fun _ hx _ hy hxy =>
    add_lt_add (hmonoTerm hA hx hy hxy) (hmonoTerm hB hx hy hxy)
  have hzero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using (hzeroTerm hA).add (hzeroTerm hB)
  have htop : Tendsto F atTop (𝓝 2) := by
    simpa only [one_add_one_eq_two] using (htopTerm R_A).add (htopTerm R_B)
  refine ⟨⟨hcontinuous, hmono, hzero, htop, ?_⟩, ?_, ?_⟩
  · have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨l, hl, hFl⟩ := (hpos.and
      (hzero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
    obtain ⟨u, hlu, hFu⟩ := ((eventually_ge_atTop l).and
      (htop.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)))).exists
    have hsub : Icc l u ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le hl hx.1
    obtain ⟨r, hr, hFr⟩ := intermediate_value_Icc hlu (hcontinuous.mono hsub)
      (show 1 ∈ Icc (F l) (F u) from ⟨le_of_lt hFl, le_of_lt hFu⟩)
    exact ⟨r, ⟨hsub hr, hFr⟩, fun s hs => hmono.injOn hs.1 (hsub hr) (hs.2.trans hFr.symm)⟩
  · intro Rs hRs hroot
    let a := exp (-π * R_A / Rs)
    let b := exp (-π * R_B / Rs)
    change a + b = 1 at hroot
    -- The square of the difference measures the slack in the upper bound.
    have hgap : (a - b) ^ 2 = 1 - 4 * (a * b) := by
      calc
        (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring
        _ = 1 - 4 * (a * b) := by rw [hroot, one_pow]
    have hprod : a * b ≤ 1 / 4 := by linarith only [hgap, sq_nonneg (a - b)]
    have hprodEq : a * b = 1 / 4 ↔ a = b := by
      constructor
      · intro h
        have hz : (a - b) ^ 2 = 0 := by linarith only [hgap, h]
        exact sub_eq_zero.mp (mul_self_eq_zero.mp (by simpa only [pow_two] using hz))
      · intro h
        rw [h, sub_self, zero_pow (by decide)] at hgap
        rw [h]
        linarith only [hgap]
    have hrewrite : a * b = exp (-(π * (R_A + R_B)) / Rs) := by
      dsimp [a, b]
      rw [← exp_add]
      congr 1
      ring
    have hquarter : exp (-(2 * log 2)) = 1 / 4 := by
      rw [show -(2 * log 2) = -log 2 + -log 2 by ring, exp_add, exp_neg_log_two]
      norm_num
    have hscale : 0 < 2 * log 2 := mul_pos (by norm_num) hlog
    have heq : Rs = π * (R_A + R_B) / (2 * log 2) ↔ a = b := by
      rw [← hprodEq, hrewrite, ← hquarter, exp_injective.eq_iff,
        div_eq_iff hRs.ne', eq_div_iff hscale.ne']
      constructor <;> intro h <;> linarith only [h]
    have heqInputs : a = b ↔ R_A = R_B := by
      change exp (-π * R_A / Rs) = exp (-π * R_B / Rs) ↔ R_A = R_B
      rw [exp_injective.eq_iff, div_left_inj₀ hRs.ne',
        mul_right_inj' (neg_ne_zero.mpr pi_pos.ne')]
    rw [hrewrite, ← hquarter, exp_le_exp, div_le_iff₀ hRs] at hprod
    refine ⟨(le_div_iff₀ hscale).2 (by linarith only [hprod]), heq.trans heqInputs, ?_⟩
    intro h
    rw [heq.mpr (heqInputs.mpr h), ← h]
    ring
  · intro Rs hRs hroot
    let m := π * min R_A R_B / log 2
    have hm : 0 < m := div_pos (mul_pos pi_pos (lt_min hA hB)) hlog
    -- At the lower endpoint the summand with the smaller resistance is exactly one half.
    have atSmaller {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
        let t := π * p / log 2
        exp (-π * p / t) + exp (-π * q / t) ≤ 1 ∧
          (exp (-π * p / t) + exp (-π * q / t) = 1 ↔ p = q) := by
      intro t
      have ht : 0 < t := div_pos (mul_pos pi_pos hp) hlog
      have hhalf : exp (-π * p / t) = 1 / 2 := exp_at_log_bound hp
      have hother : exp (-π * q / t) ≤ exp (-π * p / t) :=
        exp_le_exp.mpr (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonpos_left hpq (neg_nonpos.mpr pi_pos.le)) ht.le)
      have hotherEq : exp (-π * q / t) = exp (-π * p / t) ↔ p = q := by
        rw [exp_injective.eq_iff, div_left_inj₀ ht.ne',
          mul_right_inj' (neg_ne_zero.mpr pi_pos.ne'), eq_comm]
      rw [hhalf] at hother hotherEq ⊢
      refine ⟨by linarith only [hother], ?_⟩
      constructor
      · intro h
        exact hotherEq.mp (by linarith only [h])
      · intro h
        linarith only [hotherEq.mpr h]
    have hendpoint : F m ≤ 1 ∧ (F m = 1 ↔ R_A = R_B) := by
      rcases le_total R_A R_B with h | h
      · simpa only [F, m, min_eq_left h] using atSmaller hA h
      · simpa only [F, m, min_eq_right h, add_comm, eq_comm (a := R_B) (b := R_A)] using
          atSmaller hB h
    refine ⟨?_, ?_⟩
    · by_contra! h
      exact (not_lt_of_ge hendpoint.1) (hroot ▸ hmono hRs hm h)
    · constructor
      · intro h
        change Rs = m at h
        exact hendpoint.2.mp (h ▸ hroot)
      · intro h
        exact hmono.injOn hRs hm (hroot.trans (hendpoint.2.mpr h).symm)

end WantedExt.Physics
