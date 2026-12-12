/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BeurlingAhlforsL2
public import MathlibExt.Analysis.BeurlingAhlforsBounds

/-!
# Catalogue bounds for the Beurling–Ahlfors transform

All three catalogue bounds from Optimization Problems record 54a are now proved:
- `l2Norm_wanted` in `MathlibExt.Analysis.BeurlingAhlforsL2`,
- `lehtoLowerBound_wanted` and `banuelosJanakiramanUpperBound_wanted` in
  `MathlibExt.Analysis.BeurlingAhlforsBounds`.
-/
