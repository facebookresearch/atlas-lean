/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Analysis.SingularSequencesWanted

/-! Smoke test for the theorem and historical re-exports from the old import path. -/

#guard_msgs (drop info) in
#check ContinuousLinearMap.mem_essentialSpectrum_tfae

#guard_msgs (drop info) in
#check MathlibExt.Analysis.InnerProductSpace.NormalApproximateSpectrum.IsApproximateEigenvalue

#guard_msgs (drop info) in
#check ProofWanted
