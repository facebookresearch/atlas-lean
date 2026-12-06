/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.EditDistance.Algorithm
public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Biology.OrderedJaccardWanted

open Cslib.Algorithms.Lean Cslib.Bioinformatics.Assembly.DeBruijn

/-- The set of words occurring as complete length-`k` windows. -/
def kmerSet {α : Type*} [DecidableEq α] (k : ℕ) (s : List α) : Finset (List α) :=
  (kmers k s).toFinset

/-- Valid equal-window pairs with the same strict order in both coordinates. -/
def ColinearMatching {α : Type*} (k : ℕ) (s t : List α)
    (matching : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ matching, p.1 < (kmers k s).length ∧ p.2 < (kmers k t).length ∧
    (kmers k s)[p.1]? = (kmers k t)[p.2]?) ∧
  ∀ p ∈ matching, ∀ q ∈ matching, p.1 < q.1 ↔ p.2 < q.2

/-- Maximum cardinality over all colinear matchings, including the empty matching. -/
noncomputable def colinearSize {α : Type*} (k : ℕ) (s t : List α) : ℕ := by
  classical
  exact (((Finset.range (kmers k s).length).product
    (Finset.range (kmers k t).length)).powerset.filter
      (ColinearMatching k s t)).sup Finset.card

/-- Ordered Jaccard index; division by zero is totalized to zero. -/
noncomputable def orderedJaccard {α : Type*} [DecidableEq α]
    (k : ℕ) (s t : List α) : ℝ :=
  (colinearSize k s t : ℝ) / ((kmerSet k s ∪ kmerSet k t).card : ℝ)

/-- Jaccard index of two finite sets; division by zero is totalized to zero. -/
noncomputable def jaccard {β : Type*} [DecidableEq β] (S T : Finset β) : ℝ :=
  ((S ∩ T).card : ℝ) / ((S ∪ T).card : ℝ)

/-- Ancestral base positions in the output of an edit history. Only retention preserves a
position; substitutions and insertions have no unmutated ancestral origin. -/
def retainedOrigins {α : Type*} : ℕ → EditScript α → List (Option ℕ)
  | _, [] => []
  | a, .keep _ :: history => some a :: retainedOrigins (a + 1) history
  | a, .delete _ :: history => retainedOrigins (a + 1) history
  | a, .insert _ :: history => none :: retainedOrigins a history
  | a, .substitute _ _ :: history => none :: retainedOrigins (a + 1) history

/-- A descendant window consists entirely of retained consecutive ancestral bases. -/
def UnmutatedWindow {α : Type*} (k : ℕ) (ancestor s : List α)
    (history : EditScript α) (i a : ℕ) : Prop :=
  i + k ≤ s.length ∧ a + k ≤ ancestor.length ∧
    (s.drop i).take k = (ancestor.drop a).take k ∧
    ((retainedOrigins 0 history).drop i).take k =
      (List.range k).map (fun r => some (a + r))

/-- Bounds the lengths of contiguous insertion and deletion runs in an edit history. -/
def SmallIndels {α : Type*} (bound : ℕ) (history : EditScript α) : Prop :=
  (∀ bases : List α, (bases.map EditStep.insert).IsInfix history → bases.length ≤ bound) ∧
  (∀ bases : List α, (bases.map EditStep.delete).IsInfix history → bases.length ≤ bound)

/-- Simultaneous left-to-right scan of occurrence lists. `shared` is a membership oracle for
shared words. The result records the match count and an upper bound on primitive tests,
charging three tests per iteration (two membership tests and one equality test). -/
def scan {α : Type*} [DecidableEq α] (shared : List α → Bool) :
    List (List α) → List (List α) → ℕ × ℕ
  | [], _ => (0, 0)
  | _ :: _, [] => (0, 0)
  | x :: xs, y :: ys =>
      if !shared x then
        let result := scan shared xs (y :: ys)
        (result.1, result.2 + 3)
      else if !shared y then
        let result := scan shared (x :: xs) ys
        (result.1, result.2 + 3)
      else if x = y then
        let result := scan shared xs ys
        (result.1 + 1, result.2 + 3)
      else
        let result := scan shared xs (y :: ys)
        (result.1, result.2 + 3)
termination_by left right => left.length + right.length

/-- For paralogs copied from a common ancestor, with separate point-mutation and bounded-indel
histories, no repeated `k`-mers, and every shared word retained from the same ancestral window,
the maximum colinear matching has size equal to the shared-word set. Consequently the ordered
Jaccard index equals the ordinary `k`-mer Jaccard index and its intersection/union formula.
The maximum size is computed by a simultaneous scan in linear time.

The deterministic histories represent the two independently diverging copies; the assertion
holds for every such pair of histories, without a probabilistic mutation model. `indelBound`
is an explicit bound for the source's qualitative "small indels", for which no numerical cutoff
is specified. `hk` expresses the usual positive window length. Empty spectra are allowed, using
Lean's zero-denominator convention. No segmental-duplication length or overlap threshold is
required by this lemma.

The linear bound counts unit-cost shared-membership and word-equality tests on the occurrence
lists. Thus it uses the usual fixed-`k`, preprocessed-membership cost model; constructing windows
or a membership table is outside the scan's cost. It does not assert uniformly linear bit
complexity for variable `k` or for list-based membership searches.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, "Fast characterization of segmental
duplication structure in multiple genome assemblies", Algorithms for Molecular Biology 17:4
(2022), Definition 1 and Lemma 1, https://doi.org/10.1186/s13015-022-00210-2. -/
public theorem_wanted orderedJaccard_eq_jaccard_of_paralogs
    {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (k indelBound : ℕ) (ancestor s t : List α) (leftHistory rightHistory : EditScript α)
    (hk : 0 < k) (hleftHistory : leftHistory.Transforms ancestor s)
    (hrightHistory : rightHistory.Transforms ancestor t)
    (hleftIndels : SmallIndels indelBound leftHistory)
    (hrightIndels : SmallIndels indelBound rightHistory)
    (hs : (kmers k s).Nodup) (ht : (kmers k t).Nodup)
    (hshared : ∀ i, i < (kmers k s).length → ∀ j, j < (kmers k t).length →
      (kmers k s)[i]? = (kmers k t)[j]? →
        ∃ a, UnmutatedWindow k ancestor s leftHistory i a ∧
          UnmutatedWindow k ancestor t rightHistory j a) :
    colinearSize k s t = (kmerSet k s ∩ kmerSet k t).card ∧
    orderedJaccard k s t = jaccard (kmerSet k s) (kmerSet k t) ∧
    orderedJaccard k s t =
      ((kmerSet k s ∩ kmerSet k t).card : ℝ) /
        ((kmerSet k s ∪ kmerSet k t).card : ℝ) ∧
    ∀ shared : List α → Bool,
      (∀ w, shared w = true ↔ w ∈ kmerSet k s ∩ kmerSet k t) →
        (scan shared (kmers k s) (kmers k t)).1 = colinearSize k s t ∧
        (scan shared (kmers k s) (kmers k t)).2 ≤ 3 * (s.length + t.length)

end WantedExt.Biology.OrderedJaccardWanted
