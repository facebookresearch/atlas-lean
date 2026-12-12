/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From a stretched-exponential Roth bound to logarithmic bounds

The analytical reduction uses the fact that $x^s\exp(-cx^b)$ tends to zero for positive
$b$ and $c$. The extremal bound supplying the premise is separate.
-/

namespace AdditiveCombinatorics

open Filter
open scoped Topology

private theorem tendsto_log_rpow_mul_stretched_exp {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (s : ℝ) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ s *
      Real.exp (-c * Real.log (n : ℝ) ^ b)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (Real.log (n : ℝ) ^ b) ^ (s / b) *
      Real.exp (-c * Real.log (n : ℝ) ^ b)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s / b) c hc).comp
      ((tendsto_rpow_atTop hb).comp hlog)
  apply h.congr'
  filter_upwards [hlog.eventually_ge_atTop 0] with n hn
  have hb' : b * (s / b) = s := by field_simp
  simp only [← Real.rpow_mul hn, hb']

private theorem eventual_log_power_bound {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hexp : ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * Real.log (n : ℝ) ^ b)) (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, (rothNumberNat n : ℝ) ≤ n / Real.log (n : ℝ) ^ s := by
  have h := (tendsto_log_rpow_mul_stretched_exp hb hc s).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hexp, h, eventually_ge_atTop (2 : ℕ)] with n he hn htwo
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : 0 < Real.log (n : ℝ) ^ s := Real.rpow_pos_of_pos (Real.log_pos hn1) _
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ ((n : ℝ) * Real.exp (-c * Real.log (n : ℝ) ^ b)) * Real.log (n : ℝ) ^ s :=
      mul_le_mul_of_nonneg_right he hp.le
    _ = (n : ℝ) * (Real.log (n : ℝ) ^ s * Real.exp (-c * Real.log (n : ℝ) ^ b)) := by ring
    _ ≤ n := by
      have hle : Real.log (n : ℝ) ^ s * Real.exp (-c * Real.log (n : ℝ) ^ b) ≤ 1 := hn.le
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)

/-- **Logarithmic bounds from a stretched-exponential Roth bound.** Let $r_3(n)$ be the largest
size of a subset of $\{0,\ldots,n-1\}$ containing no nontrivial three-term arithmetic progression.
Suppose $b,c>0$ and $r_3(n)\le n\exp(-c(\log n)^b)$ for all sufficiently large natural numbers $n$.
For each $s>0$ there is a constant $K$ such that $r_3(n)\le Kn/(\log n)^s$ for every $n\ge2$.

The bounded range below the asymptotic cutoff uses $r_3(n)\le n$. This is the analytical deduction
from the form of the bound in Kelley and Meka, *Strong bounds for 3-progressions*, FOCS 2023,
[arXiv:2302.05537](https://arxiv.org/abs/2302.05537). -/
public theorem rothNumberNat_le_const_mul_div_log_rpow_of_stretched_exp {b c : ℝ}
    (hb : 0 < b) (hc : 0 < c)
    (hexp : ∀ᶠ n : ℕ in atTop,
      (rothNumberNat n : ℝ) ≤ n * Real.exp (-c * Real.log (n : ℝ) ^ b))
    {s : ℝ} (hs : 0 < s) :
    ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → (rothNumberNat n : ℝ) ≤ K * n / Real.log (n : ℝ) ^ s := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (eventual_log_power_bound hb hc hexp s)
  let K : ℝ := max 1 (Real.log (m : ℝ) ^ s)
  refine ⟨K, ?_⟩
  intro n hn
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hp : 0 < Real.log (n : ℝ) ^ s := Real.rpow_pos_of_pos hlog _
  have hone : 1 ≤ K := le_max_left _ _
  by_cases hmn : m ≤ n
  · refine (hm n hmn).trans ((div_le_div_iff_of_pos_right hp).2 ?_)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hone (Nat.cast_nonneg (α := ℝ) n)
  · have hlog_le : Real.log (n : ℝ) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hmn)))
    have hpK : Real.log (n : ℝ) ^ s ≤ K :=
      (Real.rpow_le_rpow hlog.le hlog_le hs.le).trans (le_max_right _ _)
    have hr : (rothNumberNat n : ℝ) ≤ n := by exact_mod_cast rothNumberNat_le n
    apply (le_div_iff₀ hp).2
    calc
      _ ≤ (n : ℝ) * Real.log (n : ℝ) ^ s := mul_le_mul_of_nonneg_right hr hp.le
      _ ≤ (n : ℝ) * K := mul_le_mul_of_nonneg_left hpK (Nat.cast_nonneg n)
      _ = _ := mul_comm _ _

end AdditiveCombinatorics
