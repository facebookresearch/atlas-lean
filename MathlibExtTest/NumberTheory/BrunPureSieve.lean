/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BrunPureSieve

open MetaMathlibExt Finset

-- The first even nontrivial truncation overcounts the survivor at a multiple of all three primes.
example : brunTruncation {2,3,5} 2 30 = 1 := by decide +kernel
