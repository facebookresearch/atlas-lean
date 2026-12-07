/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.BiexponentialResistance
import Mathlib.Tactic.NormNum

/-!
# Tests for the biexponential model of sensitive and pre-existing resistant cells
-/

open Asymptotics Filter Real Set Domains.Biology.CancerGenomics.BiexponentialResistance

namespace DomainsTest.Biology.CancerGenomics.BiexponentialResistance

/-- Non-vacuity: with `a = 1`, `b = -1`, `c = 1 / 4` and `d = 1`, `0 < c d = 1 / 4 < a |b| = 1`,
the nadir is `t* = log 2`, `V(0) = 5 / 4`, `V(log 2) = 1`, and `V(t) > 1` at every other time
`t ≥ 0`. -/
example : log (1 * |(-1 : ℝ)| / (1 / 4 * 1)) / (1 - -1) = log 2 ∧
    totalSize 1 (-1) (1 / 4) 1 0 = 5 / 4 ∧ totalSize 1 (-1) (1 / 4) 1 (log 2) = 1 ∧
    ∀ t, 0 ≤ t → t ≠ log 2 → 1 < totalSize 1 (-1) (1 / 4) 1 t := by
  have hstar : log (1 * |(-1 : ℝ)| / (1 / 4 * 1)) / (1 - -1) = log 2 := by
    rw [show (1 : ℝ) * |(-1 : ℝ)| / (1 / 4 * 1) = 2 ^ 2 by norm_num, log_pow]
    ring
  have hV : totalSize 1 (-1) (1 / 4) 1 (log 2) = 1 := by
    simp only [totalSize, neg_mul, one_mul, exp_neg, exp_log two_pos]
    norm_num
  obtain ⟨-, -, hnadir, -, -⟩ := totalSize_spec (a := 1) (b := -1) (c := 1 / 4) (d := 1)
    one_pos (by norm_num) (by norm_num) one_pos
  obtain ⟨-, hmin, -⟩ := hnadir (by norm_num) (by norm_num)
  refine ⟨hstar, by norm_num [totalSize], hV, fun t ht hne ↦ ?_⟩
  have := hmin t ht (hstar ▸ hne)
  rwa [hstar, hV] at this

/-- Without resistant cells, `V(t) = 2 e^{-t}`, which decreases strictly on `[0, ∞)` and tends
to `0`. -/
example : totalSize 2 (-1) 0 3 = (fun t ↦ 2 * exp (-1 * t)) ∧
    StrictAntiOn (totalSize 2 (-1) 0 3) (Ici 0) ∧
    Tendsto (totalSize 2 (-1) 0 3) atTop (nhds 0) :=
  (totalSize_spec (a := 2) (b := -1) (c := 0) (d := 3) two_pos (by norm_num) le_rfl
    three_pos).1 rfl

/-- The boundary case `c d = a |b|`: `V(t) = e^{-t} + e^t` is strictly increasing on
`[0, ∞)`. -/
example : StrictMonoOn (totalSize 1 (-1) 1 1) (Ici 0) :=
  (totalSize_spec (a := 1) (b := -1) (c := 1) (d := 1) one_pos (by norm_num) zero_le_one
    one_pos).2.2.2.1 (by norm_num)

/-- `V` is asymptotically equivalent to its resistant part `e^{t} / 4`, for the parameters of the
first example. -/
example : totalSize 1 (-1) (1 / 4) 1 ~[atTop] fun t ↦ 1 / 4 * exp (1 * t) :=
  ((totalSize_spec (a := 1) (b := -1) (c := 1 / 4) (d := 1) one_pos (by norm_num) (by norm_num)
    one_pos).2.2.1 (by norm_num) (by norm_num)).2.2.2.2

/-- Identifiability: a biexponential with `a' > 0`, `b' < 0`, `c' ≥ 0` and `d' > 0` that agrees
with the first example's `V` on `[0, 2]`, an interval past its nadir `log 2`, has
`c' / (a' + c') = 1 / 5`, `b' = -1` and `d' = 1`. -/
example (a' b' c' d' : ℝ) (ha' : 0 < a') (hb' : b' < 0) (hc' : 0 ≤ c') (hd' : 0 < d')
    (h : EqOn (totalSize a' b' c' d') (totalSize 1 (-1) (1 / 4) 1) (Icc 0 2)) :
    c' / (a' + c') = 1 / 5 ∧ b' = -1 ∧ d' = 1 := by
  have hstar : log (1 * |(-1 : ℝ)| / (1 / 4 * 1)) / (1 - -1) < 2 := by
    rw [show (1 : ℝ) * |(-1 : ℝ)| / (1 / 4 * 1) = 4 by norm_num]
    have := log_lt_sub_one_of_pos (x := 4) (by norm_num) (by norm_num)
    linarith
  obtain ⟨hf, hb, hd⟩ := (totalSize_spec (a := 1) (b := -1) (c := 1 / 4) (d := 1) one_pos
    (by norm_num) (by norm_num) one_pos).2.2.2.2 (by norm_num) (by norm_num) a' b' c' d' 2
    ha' hb' hc' hd' hstar h
  exact ⟨by rw [hf]; norm_num, hb, hd⟩

/-- The regrowth is needed: without resistant cells, `c = 0`, the time course `V(t) = e^{-t}` is
the same for every resistant growth rate `d`, so it does not determine `d`. -/
example : totalSize 1 (-1) 0 1 = totalSize 1 (-1) 0 2 ∧ (1 : ℝ) ≠ 2 := by
  refine ⟨funext fun t ↦ ?_, by norm_num⟩
  simp [totalSize]

/-- The sign conditions on the second parameter set are needed: exchanging the sensitive and the
resistant compartments gives the same time course with the rates `b` and `d` exchanged. -/
example : totalSize 1 (-1) (1 / 4) 1 = totalSize (1 / 4) 1 1 (-1) := by
  funext t
  simp only [totalSize]
  ring

end DomainsTest.Biology.CancerGenomics.BiexponentialResistance
