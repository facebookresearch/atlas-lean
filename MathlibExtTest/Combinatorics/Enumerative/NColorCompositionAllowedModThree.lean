/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.Enumerative.NColorCompositionAllowedModThree

open MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

private def allowed (n : ℕ) (l : List (ℕ × ℕ))
    (h : (∀ p ∈ l, ValidColor p) ∧ (l.map Prod.fst).sum = n) : ColorCompAllowed 2 n :=
  ⟨l, h⟩

private def restricted (n : ℕ) (l : List ℕ) (hs : l.sum = n)
    (h : ∀ k ∈ l, ValidResidue k) : {c : Composition n // ∀ k ∈ c.blocks, ValidResidue k} :=
  ⟨⟨l, fun {k} hk => by have := h k hk; omega, hs⟩, h⟩

-- The least possible total and no trailing triples.
example : (modThreeEquiv 1 (by decide) (allowed 2 [(2, 2)] (by decide))).val.blocks = [1] := rfl
example : ((modThreeEquiv 1 (by decide)).symm
    (restricted 1 [1] (by decide) (by decide))).val = [(2, 2)] := rfl

-- One triple after the first token, which changes from 3 to 2.
example : (modThreeEquiv 5 (by decide)
    (allowed 6 [(3, 3), (3, 3)] (by decide))).val.blocks = [5] := rfl
example : ((modThreeEquiv 5 (by decide)).symm
    (restricted 5 [5] (by decide) (by decide))).val = [(3, 3), (3, 3)] := rfl

-- Two consecutive triples form a single run.
example : (modThreeEquiv 7 (by decide)
    (allowed 8 [(2, 2), (3, 3), (3, 3)] (by decide))).val.blocks = [7] := rfl
example : ((modThreeEquiv 7 (by decide)).symm
    (restricted 7 [7] (by decide) (by decide))).val = [(2, 2), (3, 3), (3, 3)] := rfl

-- Hopkins and Wang, Figure 6: a triple joins an interior token 1.
example : (modThreeEquiv 11 (by decide)
    (allowed 12 [(5, 3), (3, 2), (4, 3)] (by decide))).val.blocks = [2, 1, 1, 2, 4, 1] := rfl
example : ((modThreeEquiv 11 (by decide)).symm
    (restricted 11 [2, 1, 1, 2, 4, 1] (by decide) (by decide))).val =
      [(5, 3), (3, 2), (4, 3)] := rfl
