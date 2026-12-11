/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TheFirstFailedLiftsOfTwoMutualWieferichPairs

open MetaMathlibExt

example : (3 : ZMod (1006003 ^ 3)) ^ (1006003 - 1) ≠ 1 :=
  the_first_failed_lifts_of_two_mutual_wieferich_pairs.2.2.2.2.1.2.2.1
