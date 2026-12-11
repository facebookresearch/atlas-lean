/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UniformHammingRate

open InformationTheory Real

-- A uniform ternary source has zero rate at distortion two thirds, not at one half.
example := (uniform_hamming_rate (X := Fin 3) (by decide) (2 / 3) (by norm_num)).2 (by norm_num)
