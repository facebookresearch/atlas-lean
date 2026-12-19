/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneSpareThreeSiteConcentration
import Mathlib.Tactic

open Finset

-- Six equally weighted request tickets at four distinct sites. Start at the
-- address of the first draw, then spend the shortest trip available to reach
-- the second. Compare all four possible fixed spare sites.
private def site (t : Fin 6) : ℕ := if t=0 then 0 else if t=1 then 1 else if t=5 then 3 else 2
private def trip (a b : ℕ) := (a-b)+(b-a)
private def bill (s : ℕ) := ∑ i : Fin 6,∑ j : Fin 6,min (trip (site i) (site j)) (trip s (site j))

example : (∑ i : Fin 6,∑ j : Fin 6,trip (site i) (site j))=36 ∧
    bill 0=25 ∧ bill 1=21 ∧ bill 2=19 ∧ bill 3=25 := by decide
