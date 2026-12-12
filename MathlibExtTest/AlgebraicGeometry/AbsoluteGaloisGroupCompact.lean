/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AbsoluteGaloisGroupCompact
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.RatFunc.Basic
import Batteries.Tactic.Lint

/-! # Tests for compactness of absolute Galois groups -/

open WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

example (K : Type) [Field K] (s : Set (Field.absoluteGaloisGroup K)) (hs : IsClosed s) :
    IsCompact s := by
  haveI := source_absolute_galois_compact K
  exact hs.isCompact

-- The function field of one variable over the field of two elements is imperfect.
example : IsCompact (Set.univ : Set (Field.absoluteGaloisGroup (RatFunc (ZMod 2)))) :=
  (source_absolute_galois_compact (RatFunc (ZMod 2))).isCompact_univ

#print axioms source_absolute_galois_compact
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.AbsoluteGaloisGroupCompact
