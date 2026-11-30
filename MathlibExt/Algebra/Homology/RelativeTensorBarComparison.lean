/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RelativeTensorBar

/-!
# Compatibility import for the relative tensor bar

The internal monoid, its left and right actions, and the relative bar simplicial module are
provided by `RelativeTensorBar`. This old import path remains for existing callers; it contains
no separate comparison or homology construction.
-/
