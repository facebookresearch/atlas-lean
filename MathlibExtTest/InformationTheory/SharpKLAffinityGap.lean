/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SharpKLAffinityGap

open InformationTheory Finset Real

-- A point mass against the fair bit is the reference conditioned on a proper subset.
example := (sharp_kl_affinity_gap (fun b : Bool => if b then (1:ℝ) else 0)
  (fun _ => (1:ℝ)/2) (by intro b; cases b <;> norm_num) (by norm_num)
  (by norm_num) (by norm_num)).2.2.1
