/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.MintermPairCliqueDecoder
public meta import CSLibExt.Complexity.BooleanFunctions.MintermPairCliqueDecoder

open MintermPairs
example : Family ({{true},{false}} : Finset (Finset Bool)) := by
  simpa using Family.choice (Family.atom true) (Family.atom false) (by decide)
