/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeTypeMajorityGarblingPlane
import Mathlib.Tactic

open InformationTheory Set

-- Three distinct pairwise simulators at 3/10, 1/2, 3/5 cannot be made into one.
example : let M := fun t : ℝ => 3*t^2-2*t^3
    let g := fun a b t : ℝ => a+(b-a)*M t
    (g (21/142) (121/142) (3/10)=3/10 ∧ g (21/142) (121/142) (1/2)=1/2) ∧
      (g (6/37) (31/37) (1/2)=1/2 ∧ g (6/37) (31/37) (3/5)=3/5) ∧
      (g (3/20) (38/45) (3/10)=3/10 ∧ g (3/20) (38/45) (3/5)=3/5) ∧
      ¬∃ a∈Icc (0:ℝ) 1,∃ b∈Icc (0:ℝ) 1,∀ t∈({3/10,1/2,3/5}:Finset ℝ),g a b t=t := by
  intro M g; refine ⟨by norm_num [g,M],by norm_num [g,M],by norm_num [g,M],?_⟩
  intro joint
  have bad := (three_type_majority_garbling_plane (3/10) (1/2) (3/5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1.mp joint
  norm_num at bad
