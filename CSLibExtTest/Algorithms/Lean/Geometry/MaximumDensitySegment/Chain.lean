/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.Chain
meta import CSLibExt.Algorithms.Lean.Geometry.MaximumDensitySegment.Chain

/-! Collinear starts can be pruned; a high middle point can also be removed. -/

namespace Cslib.Algorithms.Lean.MaximumDensitySegment.TestsChain

private def check : IO Unit := do
  let l : List Point := [⟨0,0,0⟩,⟨1,1,3⟩,⟨2,2,2⟩,⟨3,3,3⟩]
  unless (chain l).map Point.index == [0,3] do throw (IO.userError "dominated or tied start")
  let a : Point := ⟨4,4,5⟩
  unless l.all (fun p => (chain l).any (fun q => slope p a ≤ slope q a)) do
    throw (IO.userError "lost best slope")
#eval check

end Cslib.Algorithms.Lean.MaximumDensitySegment.TestsChain
