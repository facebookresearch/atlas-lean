/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.SuccinctCover
meta import CSLibExt.Complexity.SuccinctCover

/-! # An assignment-dependent singleton is not a cover chosen before the challenge -/
open Cslib.Complexity.SuccinctCover
private def family : Catalog := [[[(0,true)]],[[(0,false)]]]
private def masks := [[false,false],[false,true],[true,false],[true,true]]
private def challenges := [[false],[true]]
#guard challenges.all fun v => masks.any fun u => judge (packet 1 1 family) u v
#guard !(masks.any fun u => challenges.all fun v => judge (packet 1 1 family) u v)
#guard challenges.all fun v => judge (packet 1 2 family) [true,true] v
#guard !(judge (packet 1 1 family) [true,true] [false])
#guard !(judge (packet 1 0 family) [] [true])
#guard judge (packet 0 1 [[[]]]) [true] []
#guard !(judge (packet 0 1 [[]]) [true] [])
#guard !(judge (packet 0 1 []) [] [])
#guard !(judge (packet 1 1 [[[(1,false)]]]) [true] [false])
#guard !(judge (packet 1 1 [[List.replicate 4 (0,true)]]) [true] [true])
#guard !(judge (packet 1 2 family ++ [false]) [true,true] [true])
#guard !(judge (packet 1 2 family).dropLast [true,true] [false])
#guard (audit (packet 1 2 family) [true,true] [true]).1
#guard !(audit [true,true] [] []).1
-- Avoid a unary field of size 2^30. First occurrence has compact index zero; repeated uses
-- must agree even though the original variable number is much larger than the packet.
private def sparse : Catalog := [[[(2^30,true)]],[[(2^30,false)]]]
#guard (compact (2^25) sparse).length < 64
#guard judge (compact (2^25) sparse) [true,true] [false]
#guard !(judge (compact 1 sparse) [true,false] [false])
#guard judge (compact 1 sparse) [true,false] [true]

-- Three parser reads, quadratic setup, the empty catalog and two final scan charges.
#guard (audit (packet 0 0 []) [] []).2 = 102
