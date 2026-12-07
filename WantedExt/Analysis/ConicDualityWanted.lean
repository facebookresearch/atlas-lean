/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.ConicDuality

/-! # Compatibility import for weak and strong duality for conic programs -/

namespace WantedExt.Analysis.ConicDualityWanted

@[deprecated (since := "2026-12-03")]
public alias conic_weak_and_strong_duality :=
  MathlibExt.Analysis.Convex.ConicDuality.conic_weak_and_strong_duality

end WantedExt.Analysis.ConicDualityWanted
