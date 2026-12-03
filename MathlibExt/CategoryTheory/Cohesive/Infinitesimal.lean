/-
Copyright (c) 2026 Tsutomu Okano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tsutomu Okano
-/
module

public import MathlibExt.CategoryTheory.Cohesive.Basic
public import MathlibExt.CategoryTheory.Monad.LeftExactModality

/-!
# A cohesive category equipped with a left-exact modality

This bundle retains an ordinary cohesive adjoint quadruple and a separately supplied
left-exact modality. Relations between these two modal systems are additional hypotheses;
they must be established by a model when they are needed.

Adapted from `SyntheticGeometry/Cohesive/Infinitesimal.lean`.
-/

@[expose] public section

namespace CategoryTheory

universe v u v' u'

/-- Minimal differential cohesion used in this development: ordinary cohesion together with a
left-exact infinitesimal modality.  Stronger relations among the two modal systems can be added as
separate fields once a concrete model proves them. -/
class DifferentialCohesiveStructure
    (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
    extends CohesiveStructure C D where
  /-- The independently chosen left-exact modality. -/
  infinitesimal : LeftExactModality C

namespace DifferentialCohesive

variable (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
  [DifferentialCohesiveStructure C D]

/-- The infinitesimal-shape modality of a differentially cohesive category. -/
abbrev Im : LeftExactModality C :=
  DifferentialCohesiveStructure.infinitesimal (C := C) (D := D)

end DifferentialCohesive

end CategoryTheory
