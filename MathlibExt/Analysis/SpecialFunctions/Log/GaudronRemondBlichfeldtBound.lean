/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A numerical bound for Blichfeldt's estimate

For every integer `t ≥ 4`, `(1 + t)^(1/t) ≤ π/2`: the last step of the proof of Proposition 4.4
in É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, p. 13, stated as `GaudronRemond.one_add_rpow_one_div_le_pi_div_two`.
-/

@[expose] public section

open Real

namespace GaudronRemond

-- `1 + t ≤ (π/2)^t` for every integer `t ≥ 4`, by induction from `(π/2)^4 > 6`.
private lemma one_add_le_pi_div_two_pow (t : ℕ) (ht : 4 ≤ t) : (1 + t : ℝ) ≤ (π / 2) ^ t := by
  induction t, ht using Nat.le_induction with
  | base =>
    have h : (1.570796 : ℝ) ^ 4 ≤ (π / 2) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [pi_gt_d6]) 4
    norm_num at h ⊢
    linarith
  | succ n hn ih =>
    have hpi : (3 / 2 : ℝ) ≤ π / 2 := by linarith [pi_gt_three]
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    push_cast
    nlinarith

/-- **A numerical bound for Blichfeldt's estimate.** For every integer $t \ge 4$,

$$(1 + t)^{1/t} \le \frac{\pi}{2}.$$

Gaudron and Rémond use it to turn Blichfeldt's bound
$\gamma_{2t}\, t!^{-1/t} \le \frac{2}{\pi} (t + 1)^{1/t}$ into $\gamma_{2t}\, t!^{-1/t} \le 1$ for
$t \ge 4$. The proof shows $1 + t \le (\pi/2)^t$ by induction from $(\pi/2)^4 > 6$, using
$\pi > 3.141592$.

Source: É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*,
arXiv:1105.1230v1, <https://arxiv.org/abs/1105.1230v1>, the end of the proof of Proposition 4.4,
p. 13 ("si $t \ge 4$, on a $(1 + t)^{1/t} \le \pi/2$"). -/
theorem one_add_rpow_one_div_le_pi_div_two (t : ℕ) (ht : 4 ≤ t) :
    (1 + t : ℝ) ^ (1 / (t : ℝ)) ≤ π / 2 := by
  have ht0 : t ≠ 0 := by omega
  calc (1 + t : ℝ) ^ (1 / (t : ℝ)) ≤ ((π / 2) ^ t) ^ (1 / (t : ℝ)) :=
        rpow_le_rpow (by positivity) (one_add_le_pi_div_two_pow t ht) (by positivity)
    _ = π / 2 := by
        rw [one_div, pow_rpow_inv_natCast (by positivity) ht0]

end GaudronRemond
