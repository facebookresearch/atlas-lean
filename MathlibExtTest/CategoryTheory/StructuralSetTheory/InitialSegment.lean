/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.InitialSegment
import Batteries.Tactic.Lint

/-! Axiom and unused-argument diagnostics for initial internal subgraphs. -/

#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.restrict_rel_iff
#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.IsExtensional.restrict

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.InitialSegment
