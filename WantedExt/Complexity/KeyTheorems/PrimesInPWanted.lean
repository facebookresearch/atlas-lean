/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PRIMES is in P

This module re-exports the decision problem `primesDec` and the proved statement `primes_in_P`
from `CSLibExt.Complexity.KeyTheorems.PrimesInP`, along with its other imports
`Batteries.Util.ProofWanted`, `MathlibExt.Computability.Complexity`,
`MathlibExt.Computability.BinaryNatEncoding`, `CSLibExt.Computability.Complexity.Defs`,
`CSLibExt.Computability.Complexity.Classes` and `Mathlib.Data.Nat.Prime.Basic`.

Source:
M. Agrawal, N. Kayal, and N. Saxena, "PRIMES is in P", Annals of Mathematics 160 (2004),
781-793.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Nat.Prime.Basic
public import CSLibExt.Complexity.KeyTheorems.PrimesInP
