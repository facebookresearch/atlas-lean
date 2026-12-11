/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenAffineMomentCertificate
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (X : Bool → ℝ) := even_affine_moment_certificate (fun _ : Bool => (1/2:ℝ)) X
  (by intro; norm_num) (by norm_num [Fintype.sum_bool]) 3 (by decide)
