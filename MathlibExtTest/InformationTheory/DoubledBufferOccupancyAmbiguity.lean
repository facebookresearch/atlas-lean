/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DoubledBufferOccupancyAmbiguity
import Mathlib.Tactic

open InformationTheory Finset

-- Two levels at traffic ratio four and gain three are indistinguishable
-- from four levels at ratio two and gain three halves under this audit.
example : let Z := fun (p : ℝ) (k : ℕ) => ∑ i∈range k,p^i
    let M := fun (p a : ℝ) k => (∑ i∈range k,p^i*(a*i))/Z p k
    let V := fun (p a : ℝ) k => (∑ i∈range k,p^i*(a*i)^2)/Z p k-(M p a k)^2
    (M 4 3 4-M 4 3 2,V 4 3 4-V 4 3 2)=(M 2 (3/2) 8-M 2 (3/2) 4,V 2 (3/2) 8-V 2 (3/2) 4) := by
  intro Z M V
  exact (doubled_buffer_occupancy_ambiguity 2 4 (by decide) (by decide) 4 2 3 (3/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
