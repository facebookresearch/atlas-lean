/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Continuous integer-valued functions on a compact space (Kourovka Notebook Problem 2.36)

Kourovka Notebook, Archive of Solved Problems, Problem 2.36 (V. I. Kuz'minov; question of J. de
Groot): is the group of all continuous integer-valued functions on a compact space free abelian?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Separation.Hausdorff
public import MathlibExt.Topology.LocallyConstant

@[expose] public section

namespace MathlibExt.Algebra.ContinuousIntegerFunctionsFreeKourovka2Problem36Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 2.36 (V. I.
Kuz'minov; question of J. de Groot). UnsolvedMath record UM-00700109 (`KOU-2.36`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

A compact space is a compact Hausdorff space (bicompactum), as in the Archive's argument, which maps
the Čech compactification of a discrete space onto `X`; `ℤ` carries its discrete topology. Mathlib
proves Nöbeling's theorem for profinite spaces (`LocallyConstant.freeOfProfinite`); the statement
for all compact Hausdorff spaces, `continuousIntegerFunctionsFreeAbelian_holds`, is proved in
`MathlibExt.Topology.LocallyConstant` and re-exported by this module.
-/


end MathlibExt.Algebra.ContinuousIntegerFunctionsFreeKourovka2Problem36Wanted
