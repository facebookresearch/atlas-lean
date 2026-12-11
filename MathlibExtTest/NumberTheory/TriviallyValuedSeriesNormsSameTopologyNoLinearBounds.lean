/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TriviallyValuedSeriesNormsSameTopologyNoLinearBounds

import Mathlib.Tactic.NormNum

open MetaMathlibExt

example : ∃ N M : AddGroupNorm (PowerSeries ℚ), ∀ U : Set (PowerSeries ℚ),
    (letI := N.toNormedAddCommGroup; IsOpen U) ↔ (letI := M.toNormedAddCommGroup; IsOpen U) := by
  obtain ⟨N,M,_,_,_,T,_⟩ := trivially_valued_series_norms_same_topology_no_linear_bounds
    (K:=ℚ) (e:=1/2) (d:=1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨N,M,T⟩
