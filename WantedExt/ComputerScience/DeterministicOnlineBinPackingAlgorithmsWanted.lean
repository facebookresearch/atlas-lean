/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.BinPacking.VolumeBound
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.BinPacking

open scoped ENNReal

def firstFitInsert (C a : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[a]]
  | bin :: bins =>
    if bin.sum + a ≤ C then (bin ++ [a]) :: bins
    else bin :: firstFitInsert C a bins

def firstFit (C : ℕ) (items : List ℕ) : List (List ℕ) :=
  items.foldl (fun bins a => firstFitInsert C a bins) []

def BinwiseExtends (earlier later : List (List ℕ)) : Prop :=
  ∃ additions newBins : List (List ℕ),
    additions.length = earlier.length ∧
    later = List.zipWith (fun bin extra => bin ++ extra) earlier additions ++ newBins

noncomputable def binsWith (P : ℕ → Prop) (bins : List (List ℕ)) : ℕ := by
  classical
  exact bins.countP (fun bin => decide (∃ a ∈ bin, P a))

noncomputable def ratioAtOptimum (C : ℕ) (pack : List ℕ → List (List ℕ))
    (n : ℕ) : ℝ≥0∞ :=
  ⨆ (items : List ℕ) (hfit : ∀ a ∈ items, a ≤ C)
    (_hopt : optBins items C hfit = n),
    ((pack items).length : ℝ≥0∞) / (n : ℝ≥0∞)

noncomputable def binPackingAsymptoticRatio (C : ℕ)
    (pack : List ℕ → List (List ℕ)) : ℝ≥0∞ :=
  Filter.limsup (ratioAtOptimum C pack) Filter.atTop

structure OnlineBinPackingSpecification where
  isAlgorithm : (List ℕ → List (List ℕ)) → Prop
  competitiveRatio : (List ℕ → List (List ℕ)) → ℝ≥0∞

/-- **Irrevocable prefix packings, First Fit, and the asymptotic competitive ratio.** The
specification characterizes prefix-packing functions that start with no bins and, on each arrival,
append the item to one existing bin with room or open one new bin. Every admissible prefix is packed
feasibly. The argument is exactly the observed prefix, so no future items are available.

For every such function and individually fitting concatenation, the packing extends
that of the earlier prefix bin by bin, with further bins appended. If all new items
fail a predicate, the number of bins containing an item satisfying it is unchanged.
First Fit scans bins in creation order and uses the first with room, opening a bin
only if none fits; its prefix-packing function satisfies the same specification.

The specification also carries the asymptotic competitive ratio: the limsup as the
natural optimum bin count tends to infinity of the supremum of bins used divided by
that optimum, over individually fitting inputs with that optimum. Ratios take values
in the extended nonnegative reals; an empty supremum is zero, and division by zero
uses their convention (zero divided by zero is zero, positive divided by zero is
infinity). The index zero does not affect the limsup.

Sizes and capacity are natural numbers; zero sizes and zero capacity are allowed.
Bins are ordered by creation and items within each bin by arrival. Updates preserve
all earlier occurrences and bin assignments, including repeated sizes, and open no
empty bins.

Balogh et al. use positive rational item sizes and unit-capacity bins. Here sizes and capacity are
natural numbers, and the specification includes the two prefix invariants.

Source: A. C.-C. Yao, *New Algorithms for Bin Packing*, Journal of the ACM 27(2), 1980, pp. 207–227
(abstract: large-optimum ratio and First Fit as an online algorithm).

Source: J. Balogh, J. Békési, G. Dósa, L. Epstein and A. Levin, *A New and Improved Algorithm for
Online Bin Packing*, ESA 2018, §1, p. 5:2 (online placement, the asymptotic ratio, and
First Fit). -/
def_wanted deterministicOnlineBinPackingAlgorithm (C : ℕ) :
    { spec : OnlineBinPackingSpecification //
      (∀ pack : List ℕ → List (List ℕ), spec.isAlgorithm pack ↔
        pack [] = [] ∧
        ∀ items : List ℕ, (∀ a ∈ items, a ≤ C) →
          IsPacking items C (pack items) ∧
          ∀ a : ℕ, a ≤ C →
            pack (items ++ [a]) = pack items ++ [[a]] ∨
            ∃ (before : List (List ℕ)) (bin : List ℕ) (after : List (List ℕ)),
              pack items = before ++ bin :: after ∧
              bin.sum + a ≤ C ∧
              pack (items ++ [a]) = before ++ (bin ++ [a]) :: after) ∧
      (∀ (pack : List ℕ → List (List ℕ)) (l1 l2 : List ℕ),
        spec.isAlgorithm pack → (∀ a ∈ l1 ++ l2, a ≤ C) →
          BinwiseExtends (pack l1) (pack (l1 ++ l2))) ∧
      (∀ (pack : List ℕ → List (List ℕ)) (l1 l2 : List ℕ) (P : ℕ → Prop),
        spec.isAlgorithm pack → (∀ a ∈ l1 ++ l2, a ≤ C) →
          (∀ a ∈ l2, ¬ P a) →
          binsWith P (pack (l1 ++ l2)) = binsWith P (pack l1)) ∧
      spec.isAlgorithm (firstFit C) ∧
      (∀ pack : List ℕ → List (List ℕ),
        spec.competitiveRatio pack = binPackingAsymptoticRatio C pack) }

end Cslib.Algorithms.Lean.Online.BinPacking
