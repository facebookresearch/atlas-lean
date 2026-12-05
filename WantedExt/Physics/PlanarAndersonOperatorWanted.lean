/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The disorder law and operator formula are adapted from the `openai/math` comparator
`lean/ComparatorChallenges/PlanarAndersonSpectrum.lean` at revision
`3344da59991ed94f9ba711217b29c1d760badfa6`.
The companion bounded realization at the same revision is in
`lean/OAI/MathematicalPhysics/PlanarAnderson/Spectrum.lean`; no proof code was copied.

The source's `lean/LICENSE` at that revision provides the Apache License,
Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in lean/formalization.yaml).
Neither cited Lean file nor the applicable license names a copyright holder or
individual authors for these portions.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Physics.QuantumMechanics.PlanarAndersonOperator
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure

/-! # The square-lattice Anderson operator

The bounded self-adjoint realization under independent uniform disorder.
- Two-dimensional nearest-neighbor hopping uses the adjacency convention, without a diagonal shift.
- Real multiplication by the potential adds a diagonal term.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Physics

open MeasureTheory
open scoped ENNReal lp

end WantedExt.Physics
