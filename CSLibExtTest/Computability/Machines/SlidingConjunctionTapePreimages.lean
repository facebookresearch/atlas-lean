/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.SlidingConjunctionTapePreimages
public meta import CSLibExt.Computability.Machines.SlidingConjunctionTapePreimages

open ErodeTape
example : Full 3 {t | t<5} 2 := by intro t l r; exact r
example : ¬Full 3 {t | t<5} 3 := by intro h; exact (by decide : ¬5<5) (h 5 (by decide) (by decide))
