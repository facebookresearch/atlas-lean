/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PetersenTwoFactorization.Certificates

namespace PetersenTwoFactorizationCertificateTest
open SimpleGraph.PetersenTwoFactorization Finset

-- Fiber counts alone allow the incoming and outgoing ID to coincide. The maps are not
-- an orientation of a loopless graph on a singleton vertex set.
example : DirectedFactor (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => 0) univ := by
  unfold DirectedFactor fiber
  decide +kernel

end PetersenTwoFactorizationCertificateTest
