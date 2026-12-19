/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.StrongMixtureKLGap

open InformationTheory Real

-- Disjoint point masses mixed equally have gap at least one half nat.
example := (strong_mixture_kl_gap (fun i : Bool => if i then (1 : ℝ) else 0)
  (fun i : Bool => if i then (0 : ℝ) else 1) (fun _ => (1 : ℝ) / 2)
  (by intro i; cases i <;> norm_num) (by intro i; cases i <;> norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 2)
  (by constructor <;> norm_num)).2.2.1

private noncomputable def pt : Bool → ℝ := fun i => if i then 1 else 0
private noncomputable def qt : Bool → ℝ := fun i => if i then 0 else 1
private noncomputable def rt : Bool → ℝ := fun _ => 1 / 2

private noncomputable def gapAt (t : ℝ) : ℝ :=
  let D := fun (a b : Bool → ℝ) => ∑ i, a i * log (a i / b i)
  let m := fun i => t * pt i + (1 - t) * qt i
  t * D pt rt + (1 - t) * D qt rt - D m rt

private lemma facts (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    gapAt t = t * ∑ i, pt i * log (pt i / (t * pt i + (1 - t) * qt i)) +
        (1 - t) * ∑ i, qt i * log (qt i / (t * pt i + (1 - t) * qt i)) ∧
      2 * t * (1 - t) * ((∑ i, |pt i - qt i|) / 2) ^ 2 ≤ gapAt t :=
  let h := strong_mixture_kl_gap pt qt rt (by intro i; cases i <;> norm_num [pt])
    (by intro i; cases i <;> norm_num [qt]) (by intro i; norm_num [rt])
    (by norm_num [pt]) (by norm_num [qt]) (by norm_num [rt]) t ht
  ⟨h.2.1, h.2.2.1⟩

-- At `t = 1/3` the exact gap is `log 3 - (2/3) log 2` and the lower bound is `4/9`.
example : gapAt (1 / 3) = log 3 - 2 / 3 * log 2 ∧
    (4 / 9 : ℝ) = 2 * (1 / 3) * (1 - 1 / 3) * ((∑ i, |pt i - qt i|) / 2) ^ 2 ∧
    4 / 9 ≤ gapAt (1 / 3) := by
  obtain ⟨hid, hlb⟩ := facts (1 / 3) (by constructor <;> norm_num)
  have hb : (4 / 9 : ℝ) = 2 * (1 / 3) * (1 - 1 / 3) * ((∑ i, |pt i - qt i|) / 2) ^ 2 := by
    norm_num [pt, qt]
  refine ⟨?_, hb, hb ▸ hlb⟩
  rw [hid]
  norm_num [pt, qt]
  rw [log_div (by norm_num) (by norm_num)]
  ring

-- At both endpoints the gap vanishes, for the same disjoint laws.
example : gapAt 0 = 0 ∧ gapAt 1 = 0 := by
  constructor
  · rw [(facts 0 (by constructor <;> norm_num)).1]; norm_num [pt, qt]
  · rw [(facts 1 (by constructor <;> norm_num)).1]; norm_num [pt, qt]
