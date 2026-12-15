/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.SpiralWaveDriftForce

/-! Tests for the response-function drift forces of spiral waves: the drift-force record is
inhabited. -/

namespace DomainsTest.Biology.Physiology.SpiralWaveDriftForce

open WantedExt.Biology.SpiralWaveDriftForceWanted

-- The drift-force record carries no constraint of its own.
example : DriftForceData 2 := ⟨0, 0, 0, 0, 0⟩

end DomainsTest.Biology.Physiology.SpiralWaveDriftForce
