/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.EarthScience.StorageIndicationFunction
import Mathlib.Tactic.NormNum

/-!
# Storage-indication function tests

Both inclusions of `MathlibExt.EarthScience.storage_indication_function` are exercised on
two non-degenerate pools: an outflow-indexed working table (`S = O = id` on `[0, 1]`
with `Δt = 3`, working range `[0, 5 / 6]`), and a pool with constant zero outflow
(`S = id`, `O = 0` on `[0, 2]` with `Δt = 4`, working range `[0, 1 / 2]`).
Each case checks the range equality, attainment of an interior discharge and of both
endpoints, and exclusion of a discharge outside the range.

Sources: USDA NRCS, *National Engineering Handbook*, Part 630 Hydrology, Chapter 17
“Flood Routing” (210–VI–NEH, Amendment 69, April 2014), §630.1702(a)–(b), pp. 17–5–17–6,
§630.1702(e)–(f), pp. 17–9–17–10, Equation 17–3 and Table 17–2; Example 17–1,
Table 17–5, p. 17–15; Example 17–2, step 3, p. 17–22:
https://directives.nrcs.usda.gov/sites/default/files2/1720461124/Chapter%2017%20-%20Flood%20Routing.pdf.
FHWA, *Urban Drainage Design Manual*, HEC-22, 3rd edition, FHWA-NHI-10-009
(September 2009, revised August 2013), §8.5, Step 3, p. 8-40:
https://www.fhwa.dot.gov/engineering/hydraulics/Pubs/10009/10009.Pdf.
-/

namespace MathlibExtTest.EarthScience.StorageIndicationFunction

example :
    (fun h : ℝ => h / 3 + h / 2) '' Set.Icc 0 1 = Set.Icc 0 (5 / 6) ∧
      (5 / 12 : ℝ) ∈ (fun h : ℝ => h / 3 + h / 2) '' Set.Icc 0 1 ∧
      (0 : ℝ) ∈ (fun h : ℝ => h / 3 + h / 2) '' Set.Icc 0 1 ∧
      (5 / 6 : ℝ) ∈ (fun h : ℝ => h / 3 + h / 2) '' Set.Icc 0 1 ∧
      (1 : ℝ) ∉ (fun h : ℝ => h / 3 + h / 2) '' Set.Icc 0 1 := by
  have h := MathlibExt.EarthScience.storage_indication_function 0 1 (by norm_num) id id
    continuousOn_id (strictMono_id.strictMonoOn _) rfl
    continuousOn_id (monotone_id.monotoneOn _) rfl 3 (by norm_num)
  have htop : id (1 : ℝ) / 3 + id (1 : ℝ) / 2 = 5 / 6 := by
    change (1 : ℝ) / 3 + 1 / 2 = 5 / 6
    norm_num
  rw [htop] at h
  change (fun h : ℝ => h / 3 + h / 2) '' Set.Icc 0 1 = Set.Icc 0 (5 / 6) at h
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [Set.mem_Icc]

example :
    (fun h : ℝ => h / 4 + 0 / 2) '' Set.Icc 0 2 = Set.Icc 0 (1 / 2) ∧
      (1 / 4 : ℝ) ∈ (fun h : ℝ => h / 4 + 0 / 2) '' Set.Icc 0 2 ∧
      (0 : ℝ) ∈ (fun h : ℝ => h / 4 + 0 / 2) '' Set.Icc 0 2 ∧
      (1 / 2 : ℝ) ∈ (fun h : ℝ => h / 4 + 0 / 2) '' Set.Icc 0 2 ∧
      (1 : ℝ) ∉ (fun h : ℝ => h / 4 + 0 / 2) '' Set.Icc 0 2 := by
  have h := MathlibExt.EarthScience.storage_indication_function 0 2 (by norm_num) id
    (fun _ => 0) continuousOn_id (strictMono_id.strictMonoOn _) rfl
    continuousOn_const (monotone_const.monotoneOn _) rfl 4 (by norm_num)
  have htop : id (2 : ℝ) / 4 + (fun _ : ℝ => 0) 2 / 2 = 1 / 2 := by
    change (2 : ℝ) / 4 + 0 / 2 = 1 / 2
    norm_num
  rw [htop] at h
  change (fun h : ℝ => h / 4 + 0 / 2) '' Set.Icc 0 2 = Set.Icc 0 (1 / 2) at h
  refine ⟨h, ?_⟩
  rw [h]
  norm_num [Set.mem_Icc]

end MathlibExtTest.EarthScience.StorageIndicationFunction
