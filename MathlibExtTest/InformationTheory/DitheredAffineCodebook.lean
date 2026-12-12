/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DitheredAffineCodebook
import Mathlib.Algebra.Field.ZMod

open InformationTheory Finset

-- The two images of zero and one over the ternary field have nine equally likely joint values.
example := (dithered_affine_codebook (ZMod 3) 1 1).2.2 (fun _ => 0) (fun _ => 1)
  (by intro h; have := congrFun h (0 : Fin 1); norm_num at this) (fun _ => 2) (fun _ => 1)
