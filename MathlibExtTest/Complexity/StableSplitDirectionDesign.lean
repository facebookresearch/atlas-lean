/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.StableSplitDirectionDesign
import Mathlib.Tactic

-- Enumerate the sixteen mark words, retaining both actual sorted piles and the
-- multiplicity of the word among the five-ticket-per-card tapes.
private def paths : ℕ → ℕ → List ((List ℕ × List ℕ) × ℕ)
  | 0,_ => [(([],[]),1)]
  | n+1,a => (paths n a).flatMap fun ((l,r),v) => [((n::l,r),a*v),((l,n::r),(5-a)*v)]
private def decks (a : ℕ) := (paths 4 a).map fun ((l,r),v) => (l++r,v)
private def mass (a : ℕ) (d : List ℕ) := ((decks a).filterMap fun (k,v) =>
  if k=d then some v else none).sum
private def overlap (a : ℕ) := ((((decks a).map Prod.fst).eraseDups).map fun d =>
  min (mass a d) (mass (5-a) d)) |>.sum

example : overlap 4=445 ∧ overlap 3=535 := by decide
