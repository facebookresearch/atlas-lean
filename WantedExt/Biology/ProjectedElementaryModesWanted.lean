/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ProjectedElementaryModes

/-! # Compatibility import for projected cone elementary modes -/

public section

namespace WantedExt.Biology.ProjectedElementaryModesWanted

export Domains.Biology.Dynamics.ProjectedElementaryModes (fluxCone projectedFluxCone
  IsElementaryMode exists_elementaryMode_of_projected_extremeRay)

end WantedExt.Biology.ProjectedElementaryModesWanted
