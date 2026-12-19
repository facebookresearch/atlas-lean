/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.RandomCodeNoiseLists
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace RandomCodeNoiseListsTest
open InformationTheory.RandomCodeNoiseLists Finset

-- Three independent labels of two binary symbols give 64 codebooks. At radius one, three
-- symbols of the four-word space are in the ball, so both rivals must hit its sole complement.
example : (isolated (0 : Fin 3) (fun w : Fin 2 → Bool ↦ fun j ↦ !(w j)) 1).card = 4 := by
  rw [isolated_count _ _ _ (fun _ ↦ false)]; decide +kernel

private def table : Fin 3 → Fin 3 → Bool :=
  ![![false,false,false], ![true,true,false], ![true,false,true]]
private def flip (z : Bool) (w : Fin 3 → Bool) (j : Fin 3) :=
  if z && j == 0 then !(w j) else w j

-- When sending 000, no flip gives a singleton list, while flipping just its first bit puts
-- both other labels in the list. The actual fixed codebook's risk depends on the noise weights.
example : risk table 0 1 flip (fun z ↦ if z then 3/4 else 1/4) = 3/4 ∧
    risk table 0 1 flip (fun z ↦ if z then 1/4 else 3/4) = 1/4 := by
  have h1 : table ∉ isolated 0 (flip true) 1 := by decide +kernel
  have h0 : table ∈ isolated 0 (flip false) 1 := by decide +kernel
  simp [risk, h1, h0]

-- Independence of the law is an ensemble fact, not a claim about each codebook.
example (g : Bool → (Fin 3 → Bool) → Fin 3 → Bool) (w : Bool → ℝ) (hw : ∑ z, w z = 1) :
    (∑ C : Fin 3 → Fin 3 → Bool, risk C 0 1 g w) / 512 = 3/4 := by
  have h := mean_risk (0 : Fin 3) 1 (fun _ ↦ false) g w hw
  have hvol : (Hamming.ball (fun _ : Fin 3 ↦ false) 1).card = 4 := by decide +kernel
  norm_num [hvol, Fintype.card_fun] at h
  exact h

end RandomCodeNoiseListsTest
