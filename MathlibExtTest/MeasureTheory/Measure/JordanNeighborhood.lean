/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.JordanNeighborhood

open JordanNeighborhood Set Metric MeasureTheory BoxIntegral

-- The boundary must avoid a prescribed atom even when the atom lies in the open set.
example : ∃ S : Set ℝ, IsCompact S ∧ 0 ∈ interior S ∧ S ⊆ Ioo (-2) 2 ∧
    (1 : ℝ) ∉ frontier S := by
  obtain ⟨S, hS, hi, hu, hn, -⟩ := exists_compact_null_frontier (Measure.dirac (1 : ℝ))
    (K := {0}) (U := Ioo (-2 : ℝ) 2) isCompact_singleton isOpen_Ioo (by norm_num)
  refine ⟨S, hS, hi (mem_singleton 0), hu, ?_⟩
  intro h
  simp [Measure.dirac_apply' _ isClosed_frontier.measurableSet, h] at hn

private abbrev Line := Fin 1 → ℝ
private def B : Box (Fin 1) := ⟨0, 1, fun _ => zero_lt_one⟩
private noncomputable def mid : Line := fun _ => 1/2

-- The same neighbourhood surrounds the point and has the advertised integral in the unit box.
example : ∃ S : Set Line, mid ∈ interior S ∧ S ⊆ Box.Icc B ∧ volume (frontier S) = 0 ∧
    HasIntegral B IntegrationParams.Riemann (S.indicator (fun _ => (1 : ℝ)))
      BoxAdditiveMap.volume (volume.real S) := by
  let U : Set Line := (fun p : Line => p 0) ⁻¹' Ioo (0 : ℝ) 1
  have ho : IsOpen U := isOpen_Ioo.preimage (continuous_apply 0)
  have hm : mid ∈ U := by change 0 < 1/2 ∧ (1:ℝ)/2 < 1; norm_num
  have hu : U ⊆ Box.Icc B := by
    intro x hx
    change (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1
    exact ⟨fun i => Subsingleton.elim i 0 ▸ hx.1.le, fun i => Subsingleton.elim i 0 ▸ hx.2.le⟩
  obtain ⟨S, -, hi, hSU, hn, hJ⟩ := exists_compact_jordan_neighborhood (K := {mid})
    isCompact_singleton ho (singleton_subset_iff.mpr hm)
  exact ⟨S, hi (mem_singleton mid), hSU.trans hu, hn, hJ B (hSU.trans hu)⟩

-- Two points on opposite sides of the deleted origin eventually occur in a single compact stage.
example : ∃ S : Set Line, IsCompact S ∧ volume (frontier S) = 0 ∧
    (-1 : Line) ∈ S ∧ (1 : Line) ∈ S ∧ (0 : Line) ∉ S := by
  obtain ⟨S, hS, hstep, -, hcov⟩ := exists_nested_jordan_exhaustion (U := ({0} : Set Line)ᶜ)
    isClosed_singleton.isOpen_compl
  have hm : Monotone S := monotone_nat_of_le_succ (fun k => (hstep k).trans interior_subset)
  have hne : (1 : Line) ≠ 0 := by intro h; have := congrFun h 0; norm_num at this
  have hne' : (-1 : Line) ≠ 0 := neg_ne_zero.mpr hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov.symm ▸ (show (-1 : Line) ∈ ({0} : Set Line)ᶜ from hne'))
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov.symm ▸ (show (1 : Line) ∈ ({0} : Set Line)ᶜ from hne))
  exact ⟨S (max i j), (hS _).1, (hS _).2.1, hm (le_max_left ..) hi, hm (le_max_right ..) hj,
    fun hz => (hS _).2.2 hz rfl⟩
