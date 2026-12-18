/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.ExactIndependence
meta import CSLibExt.Complexity.ExactIndependence

/-! # A path of length two, a nonmaximum witness, empty graphs and malformed encodings -/

open Cslib.Complexity.ExactIndependence Cslib.Complexity.Karp
private def pathBits := [false,true,true] -- (0,2), (0,1), (1,2)
#guard judge (encodeKG 2 3 pathBits) [true,false,true] [true,true,true]
#guard !(judge (encodeKG 2 3 pathBits) [true,true,false] [])
-- The smaller size has a genuine positive witness but can be refuted by the two endpoints.
#guard judge (encodeKG 1 3 pathBits) [false,true,false] [false,true,true]
#guard !(judge (encodeKG 1 3 pathBits) [false,true,false] [true,false,true])
#guard judge (encodeKG 0 0 []) [] []
#guard !(judge (encodeKG 0 3 []) [false,false,false] [])
#guard !(judge [true,true] [true,true] [])
