/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PairedPalindromicTrimPeriodTemplates
public meta import MathlibExt.Combinatorics.Words.PairedPalindromicTrimPeriodTemplates

open TrimMirror
example : (∀ i<5,(i%2)=(5-1-i)%2) ∧ (∀ i,1≤i → i<6 → i%2=(6+1-1-i)%2) := by
  constructor <;> intros <;> omega
