/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Domains.Biology.Dynamics.SystemsBiology
public import Domains.Biology.Dynamics.LaplacianDynamicsMatrixTree

/-!
# Laplacian dynamics and matrix-tree steady states of regulatory microstates
-/

@[expose] public section

namespace WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted

open Matrix Finset
open MathlibExt.Biology.Dynamics.SystemsBiology
open scoped BigOperators

end WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted
