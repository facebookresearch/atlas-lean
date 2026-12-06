/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import MathlibExt.CategoryTheory.FundamentalTopos

/-!
# The fundamental theorem of topos theory

`fundamental_topos_theory`: the slice category `E/X` of an elementary topos `E`
is again an elementary topos. The trusted helper `IsTopos` (a non-hole) bundles
the four Mathlib classes that make up "elementary topos". This module re-exports
`fundamental_topos_theory`, proved in `MathlibExt.CategoryTheory.FundamentalTopos`,
together with `IsTopos`, which moved with it, along with its other imports
`Batteries.Util.ProofWanted` and `Mathlib`.

Category-(b) candidate from §54 of the Knill survey.
-/
