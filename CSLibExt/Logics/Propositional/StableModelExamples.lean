/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.StableModelExistenceDefs

/-!
# Stable models of self-negation and mutual negation

For a negative self-loop, forming the reduct makes the head true exactly when it is absent
from the proposed interpretation. Two distinct atoms under mutual default negation instead
admit two interpretations, each containing precisely one atom.

Source: M. Gelfond and V. Lifschitz, *The Stable Model Semantics for Logic Programming*,
ICLP/SLP 1988, §§2–3.
-/
