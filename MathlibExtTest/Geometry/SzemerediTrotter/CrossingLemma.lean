/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SzemerediTrotter.CrossingLemma

namespace MathlibExt.Geometry.SzemerediTrotter

/-- The crossing number is at most the number of crossings of any drawing. -/
example {V : Type*} [Fintype V] (G : SimpleGraph V) (D : GraphDrawing G) :
    CrossingNumber G ≤ (D.numCrossings : ℕ∞) :=
  iInf_le (fun D : GraphDrawing G => (D.numCrossings : ℕ∞)) D

end MathlibExt.Geometry.SzemerediTrotter
