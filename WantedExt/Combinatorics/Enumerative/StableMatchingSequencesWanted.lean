/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import MathlibExt.Combinatorics.Enumerative.GaleShapleyOneRound
public import MathlibExt.Combinatorics.Enumerative.StableMatchingDisjointProfiles
public import MathlibExt.Combinatorics.Enumerative.GaleShapleySameTaste
public import MathlibExt.Combinatorics.Enumerative.StableMatchingHellCouples
public import MathlibExt.Combinatorics.Enumerative.StableMatchingLatinSoulmates
public import MathlibExt.Combinatorics.Enumerative.StableMatchingOutcastProfiles
public import MathlibExt.Combinatorics.Enumerative.StableMatchingOutsiders
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSoulmates

set_option autoImplicit false

namespace MetaMathlibExt

namespace StableMatchingSequences

@[expose] public section

open Finset Nat

variable {n : ℕ}

end

end StableMatchingSequences

end MetaMathlibExt
