/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.InducedResistanceDosingBangBangBeforeCriticalLine
import Mathlib.Tactic.NormNum

/-! # Tests for bang-bang dosing before the critical line -/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.InducedResistanceDosing
open WantedExt.Biology.CancerGenomics.InducedResistanceDosingWanted

private noncomputable def params : Params where
  ε := 1 / 100
  α := 1
  d := 1
  pr := 1 / 2
  M := 2
  Vc := 3 / 4
  ε_nonneg := by norm_num
  α_nonneg := by norm_num
  d_pos := by norm_num
  pr_nonneg := by norm_num
  pr_lt_one := by norm_num
  M_pos := by norm_num
  Vc_pos := by norm_num
  Vc_lt := by norm_num

-- A constant half-dose on a subcritical interval is incompatible with time optimality.
example {u : ℝ → ℝ} {x : ℝ → ℝ × ℝ} {T : ℝ}
    (hopt : IsTimeOptimal params (1 / 8, 1 / 8) u x T)
    (hbefore : ∀ t ∈ Ico 0 1, tumourVolume (x t) < params.Vc)
    (hdose : ∀ t ∈ Ico 0 1, u t = 1) : False := by
  have hbang := bangBang_before_criticalLine params (by norm_num [params])
    (by norm_num [lineA, lineC, params]) (by norm_num [lineB, lineC, params])
    hopt (by norm_num [preFailureRegion, params]) (by norm_num) hbefore
  have hf : ∀ᵐ t ∂(volume.restrict (Ico (0 : ℝ) 1)), False := by
    rw [ae_restrict_iff' measurableSet_Ico] at hbang ⊢
    filter_upwards [hbang] with t ht ht'
    simpa [hdose t ht', params] using ht ht'
  rw [ae_iff] at hf
  simp [Measure.restrict_apply, Real.volume_Ico] at hf
