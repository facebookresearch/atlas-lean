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

This module re-exports the proved statement `fundamental_topos_theory`, and the
definition `IsTopos` that moved with it, from
`MathlibExt.CategoryTheory.FundamentalTopos`, along with its other imports
`Batteries.Util.ProofWanted` and `Mathlib`.

`fundamental_topos_theory`: the slice category `E/X` of an elementary topos `E`
is again an elementary topos. The trusted helper `IsTopos` (a non-hole) bundles
the four Mathlib classes that make up "elementary topos".

Category-(b) candidate from §54 of the Knill survey.
-/
