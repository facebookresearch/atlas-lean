/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.UnusedIdealOffers
import Mathlib.Tactic

open MathlibExt.GameTheory.UnusedIdealOffers

example : offered (fun _ => 3) (fun _ => 2) 0 (3, 0) := Or.inr (Or.inr ⟨0, le_rfl, Or.inl rfl⟩)
