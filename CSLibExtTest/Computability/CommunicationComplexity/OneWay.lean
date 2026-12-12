/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.CommunicationComplexity.OneWay

namespace Cslib.OneWayCommunicationComplexityWanted

open MathlibExt.Computability.CommunicationComplexity

/-- An output protocol is Bob-only: Alice has nothing left to send. -/
example : IsBobOnly (Protocol.output (X := ℕ) (Y := ℕ) true) := by
  simp only [IsBobOnly]

end Cslib.OneWayCommunicationComplexityWanted
