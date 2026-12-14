/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.SplitProjectionBicomplex

/-!
# Public receiving boundary for the actual generic-to-module comparisons

The original native column and grid comparison implementations live with the
scalar owners they compare. This public import exposes the same comparison API
without introducing a cycle through a thin homology or page wrapper.
-/
