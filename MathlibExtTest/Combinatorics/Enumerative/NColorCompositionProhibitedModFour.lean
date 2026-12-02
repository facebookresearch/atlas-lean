/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.Enumerative.NColorCompositionProhibitedModFour

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

private def prohibited (n : ℕ) (l : List (ℕ × ℕ))
    (h : (∀ p ∈ l, ValidColor p) ∧ (l.map Prod.fst).sum = n) : ColorCompProhibited 1 n :=
  ⟨l, h⟩

private def restricted (n : ℕ) (l : List ℕ) (hs : l.sum = n)
    (h : ∀ k ∈ l, ValidResidue k) : {c : Composition n // ∀ k ∈ c.blocks, ValidResidue k} :=
  ⟨⟨l, fun {k} hk => by have := h k hk; omega, hs⟩, h⟩

-- The smallest weight, then a single literal 2.
example : (modFourEquiv 1 (by decide) (prohibited 3 [(3, 3)] (by decide))).val.blocks = [1] := rfl
example : ((modFourEquiv 1 (by decide)).symm
    (restricted 1 [1] (by decide) (by decide))).val = [(3, 3)] := rfl
example : (modFourEquiv 2 (by decide) (prohibited 4 [(4, 4)] (by decide))).val.blocks = [2] := rfl
example : ((modFourEquiv 2 (by decide)).symm
    (restricted 2 [2] (by decide) (by decide))).val = [(4, 4)] := rfl

-- A single following 2 joins its predecessor, but a pair becomes a 4.
example : ((modFourEquiv 3 (by decide)).symm
    (restricted 3 [1, 2] (by decide) (by decide))).val = [(5, 5)] := rfl
example : ((modFourEquiv 5 (by decide)).symm
    (restricted 5 [1, 2, 2] (by decide) (by decide))).val = [(3, 3), (4, 4)] := rfl
example : (modFourEquiv 9 (by decide)
    (prohibited 11 [(3, 3), (4, 4), (4, 4)] (by decide))).val.blocks = [1, 2, 2, 2, 2] := rfl
example : ((modFourEquiv 9 (by decide)).symm
    (restricted 9 [1, 2, 2, 2, 2] (by decide) (by decide))).val = [(3, 3), (4, 4), (4, 4)] := rfl

-- Leading 2s: an even run gives only 4s before the initial shift is undone.
example : ((modFourEquiv 8 (by decide)).symm
    (restricted 8 [2, 2, 2, 2] (by decide) (by decide))).val = [(6, 6), (4, 4)] := rfl
example : ((modFourEquiv 10 (by decide)).symm
    (restricted 10 [2, 2, 2, 2, 2] (by decide) (by decide))).val = [(4, 4), (4, 4), (4, 4)] := rfl

-- Hopkins and Wang, Figure 9.
example : (modFourEquiv 10 (by decide)
    (prohibited 12 [(5, 4), (3, 3), (4, 4)] (by decide))).val.blocks = [2, 1, 1, 2, 2, 2] := rfl
example : ((modFourEquiv 10 (by decide)).symm
    (restricted 10 [2, 1, 1, 2, 2, 2] (by decide) (by decide))).val = [(5, 4), (3, 3), (4, 4)] := rfl
