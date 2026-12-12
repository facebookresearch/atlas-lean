/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RepunitWieferich

-- The base-three repunit of length five is 121.
example : 3 ^ (11 - 1) ≡ 1 [MOD 11 ^ 2] :=
  ((Nat.sq_dvd_prime_length_repunit_iff (p := 11) (q := 5) (a := 3)
    (by decide) (by decide) (by decide) (by decide)).1.mp (by decide)).2

-- The same repeated factor forces the residue-class condition on eleven.
example : 5 ∣ 11 - 1 := (Nat.sq_dvd_prime_length_repunit_iff (p := 11) (q := 5) (a := 3)
    (by decide) (by decide) (by decide) (by decide)).2 (by decide)
