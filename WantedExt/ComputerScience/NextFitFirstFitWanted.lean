/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.BinPacking.VolumeBound
public import Mathlib.Algebra.BigOperators.Group.List.Defs

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.BinPacking

structure NextFitFirstFit where
  nextFit : List ℕ → List (List ℕ)
  firstFit : List ℕ → List (List ℕ)

/-- **Next Fit and First Fit packings.** At capacity `C`, both algorithms map the empty
input to no bins and extend the packing one item at a time in input order. Next Fit keeps
a single open bin: the item `a ≤ C` joins the last bin when `last.sum + a ≤ C` holds,
and otherwise that bin is closed and a new last bin `[a]` is opened. First Fit keeps all
bins open: `a` joins the first bin with `bin.sum + a ≤ C`, and otherwise a new last bin
`[a]` is opened. On inputs whose items all fit individually, both return packings.

Item sizes and the capacity are natural numbers; zero sizes and zero capacity are allowed.
Bins are ordered by creation and items within each bin by arrival. The sources use
unit-capacity bins; here the capacity is an arbitrary natural number, as in the packing
prerequisite.

Source: D. S. Johnson, *Near-Optimal Bin Packing Algorithms*, PhD thesis, Massachusetts
Institute of Technology, 1973.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
Cambridge University Press, 2011. -/
def_wanted nextFitFirstFit (C : ℕ) :
    { algs : NextFitFirstFit //
      algs.nextFit [] = [] ∧
      algs.firstFit [] = [] ∧
      (∀ items : List ℕ, (∀ a ∈ items, a ≤ C) →
        IsPacking items C (algs.nextFit items)) ∧
      (∀ items : List ℕ, (∀ a ∈ items, a ≤ C) →
        IsPacking items C (algs.firstFit items)) ∧
      (∀ items : List ℕ, ∀ a : ℕ, a ≤ C →
        (∃ init : List (List ℕ), ∃ last : List ℕ,
          algs.nextFit items = init ++ [last] ∧ last.sum + a ≤ C ∧
          algs.nextFit (items ++ [a]) = init ++ [last ++ [a]]) ∨
        (algs.nextFit (items ++ [a]) = algs.nextFit items ++ [[a]] ∧
          ∀ init : List (List ℕ), ∀ last : List ℕ,
            algs.nextFit items = init ++ [last] → C < last.sum + a)) ∧
      (∀ items : List ℕ, ∀ a : ℕ, a ≤ C →
        (algs.firstFit (items ++ [a]) = algs.firstFit items ++ [[a]] ∧
          ∀ b ∈ algs.firstFit items, C < b.sum + a) ∨
        (∃ before : List (List ℕ), ∃ bin : List ℕ, ∃ after : List (List ℕ),
          algs.firstFit items = before ++ bin :: after ∧ bin.sum + a ≤ C ∧
          (∀ b ∈ before, C < b.sum + a) ∧
          algs.firstFit (items ++ [a]) = before ++ (bin ++ [a]) :: after)) }

end Cslib.Algorithms.Lean.Online.BinPacking
