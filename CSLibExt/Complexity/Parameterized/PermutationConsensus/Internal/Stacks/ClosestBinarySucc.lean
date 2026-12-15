/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BinarySucc

/-!
# Binary successor used by permutation consensus

The implementation lives in the public binary-encoding primitives. Keep the original names
available to the existing permutation-consensus machines.
-/

public section

namespace Cslib.Complexity.ClosestBinarySucc

export PolynomialEncoding.BinarySucc (incBits incBits_encodeNat carryLength carryRest carry
  run_bits run_encodeNat)

end Cslib.Complexity.ClosestBinarySucc
