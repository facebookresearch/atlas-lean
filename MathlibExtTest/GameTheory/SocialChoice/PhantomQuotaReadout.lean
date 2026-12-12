/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PhantomQuotaReadout
import Mathlib.Tactic

open MathlibExt.GameTheory.PhantomQuotaReadout

example : result 4 (fun j => min j 3) (fun _ => 2) = 2 := by decide
