/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Clustering.CentroidPartition

/-! # A nonempty cluster with a centroid distinct from both members -/

open Cslib.MachineLearning.KMeans

private noncomputable def endpoints : Fin 2 → ℝ := fun p => if p = 0 then 2 else 6

private noncomputable def single : CentroidPartition endpoints Finset.univ (Fin 1) where
  label _ := 0
  onto k := ⟨⟨0, Finset.mem_univ _⟩, Subsingleton.elim _ k⟩
  center _ := centroid (fun p : ↥(Finset.univ : Finset (Fin 2)) => endpoints p.val) Finset.univ
  center_eq k := by simp [Subsingleton.elim k 0]
  nearest _ _ := le_rfl

example : single.center 0 = 4 := by
  norm_num [single, centroid, endpoints, Fin.sum_univ_two]

example : Nearest (fun p => endpoints p.val) single.center single.label := single.kmeansNearest
