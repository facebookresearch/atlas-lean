/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.InternalGraph
import Batteries.Tactic.Lint

/-! Axiom and unused-argument diagnostics for internal graph rigidity. -/

#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.hom_eq_id
#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.iso_eq_refl
#print axioms CategoryTheory.StructuralSetTheory.InternalGraph.iso_unique

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.InternalGraph
