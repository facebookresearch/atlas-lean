/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import CSLibExt.Bioinformatics.PopulationGenetics.HudsonKaplan
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Refined incompatibility and the pairwise homoplasy index

Bruen, Philippe and Bryant test an alignment for recombination with the refined incompatibility of
two sites, the least number of mutations that one tree needs for both sites minus, for each site,
one less than its number of observed states, and with the pairwise homoplasy index $\Phi_w$, the
mean refined incompatibility of the pairs of distinct informative sites at most $k$ informative
sites apart.
This module defines both, for an alignment `χ : Fin N → Fin m → S` of $N$ sequences and $m$ sites,
with the joint maximum-parsimony score taken over rooted binary trees whose leaves are the $N$
sequences, each once, with unit costs, and proves their properties.

The source compares $\Phi_w$ with its distribution under uniform permutations of the sites, a small
value being evidence of recombination (Methods, "Significance"): without recombination all sites
share one history, and the order of the sites does not matter. This module states no permutation
distribution, significance threshold or test.

## Main definitions

* `jointMutationTotals`, `JointCompatible`, `jointHomoplasyTotals`: the mutation totals of joint
  histories of two sites, their compatibility and the homoplasy counts of their histories.
* `refinedIncompatibility`, `incompatibilityMatrix`: the refined incompatibility of two sites for
  a score matrix, and its matrix on the informative sites in alignment order.
* `integerWindow`, `windowPairs`, `pairwiseHomoplasyIndex`: the integer window $k$, the pairs of
  distinct sites at most $k$ apart and the mean $\Phi_w$ over them.
* `refinedIncompatibilityAndPhi`: the joint maximum-parsimony scores of an alignment, with their
  properties.

## Main results

* `refinedIncompatibilityAndPhi`: for an alignment with at least one sequence and at least two
  informative sites, the joint maximum-parsimony score of two sites is at least the sum of their
  numbers of observed states minus two; the refined incompatibility is nonnegative, vanishes
  exactly when the sites are compatible, and is the least number of homoplasies of a joint history;
  for two sites whose states lie in one set of two states, it vanishes exactly when the sites do
  not show all four gametes; and $\Phi_w$ is the mean of the refined incompatibility matrix over the
  $k(2n - k - 1)/2$ pairs of distinct informative sites at most $k$ apart, with $1 \le k < n$.

## Implementation notes

* The declarations keep the namespace `WantedExt.Biology.PairwiseHomoplasyWanted` and the names
  under which they were first stated, as wanted statements.
* The joint score is the least element of `jointMutationTotals`, which a caterpillar tree with the
  labeling that gives each vertex the state of its leftmost leaf makes nonempty.
* Every labeling of a tree that agrees with a site changes state at least once less than the
  number of states the site shows, as a tree with $c$ changing edges carries at most $c + 1$
  states; two labelings with $c$ and $d$ changing edges carry at most $c + d + 1$ pairs of states,
  which bounds the gametes of two compatible binary sites by three. Two binary sites that miss a
  gamete have both their splits on the caterpillar whose leaves are grouped by gamete.
* The source sets $k = wq$ for a width $w$ in bases and the proportion $q$ of informative sites,
  with no rounding rule; `integerWindow` floors $wq$ and clamps it to $[1, n - 1]$.

## References

* T. C. Bruen, H. Philippe and D. Bryant, "A Simple and Robust Statistical Test for Detecting the
  Presence of Recombination", Genetics 172 (2006), 2665–2681,
  https://doi.org/10.1534/genetics.105.048975, read on PubMed Central (PMC1456386), Methods:
  "Compatibility and incompatibility" for the joint score, its bound, the refined incompatibility
  score, compatibility, the minimum number of homoplasies, the four-gamete test, the informative
  sites and the matrix; "Test statistic ($\Phi_w$)" for the window $k = wq$ and $\Phi_w$ with its
  normalizing factor $k(2n - k - 1)/2$; "Significance" for the permutation test.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.PairwiseHomoplasyWanted

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators

/-- Put the existing unit substitution cost on every edge of a planar topology. -/
def unitTree {N : ℕ} {S : Type*} [DecidableEq S] : PlaneTree (Fin N) → Tree (Fin N) S Cost
  | .leaf x => .leaf x
  | .node a b => .node unitCost (unitTree a) unitCost (unitTree b)

/-- The number of distinct observed states, rather than the size of the state alphabet. -/
def observedStateCount {N : ℕ} {S : Type*} [DecidableEq S] (χ : Fin N → S) : ℕ :=
  (Finset.univ.image χ).card

/-- Mutation counts of two characters explained on one tree, with each sampled taxon
labeling exactly one leaf. The two site costs are kept separate, including on edges where
both sites change. -/
def jointHistoryCosts {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Set (ℕ × ℕ) :=
  {c | ∃ t : PlaneTree.On (Finset.univ : Finset (Fin N)),
    ∃ a b : S, ∃ x y : Labeling (unitTree (S := S) t.val),
      Agrees χ (unitTree t.val) a x ∧ Agrees ψ (unitTree t.val) b y ∧
      edgeCost (unitTree t.val) a x = (c.1 : WithTop ℕ) ∧
      edgeCost (unitTree t.val) b y = (c.2 : WithTop ℕ)}

/-- Total mutations in a joint history: the sum of the two site-specific counts. -/
def jointMutationTotals {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Set ℕ :=
  {c | ∃ p ∈ jointHistoryCosts χ ψ, c = p.1 + p.2}

/-- Compatibility means that both characters have a homoplasy-free realization on
one topology, each using precisely one fewer mutation than its observed state count. -/
def JointCompatible {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Prop :=
  (observedStateCount χ - 1, observedStateCount ψ - 1) ∈ jointHistoryCosts χ ψ

/-- In a history without recombination, homoplasies are the mutations in excess of
one origin for each non-ancestral observed state. Subtraction takes place in the integers. -/
def jointHomoplasyTotals {N : ℕ} {S : Type*} [DecidableEq S]
    (χ ψ : Fin N → S) : Set ℤ :=
  {h | ∃ c ∈ jointMutationTotals χ ψ,
    h = (c : ℤ) - (observedStateCount χ - 1) - (observedStateCount ψ - 1)}

/-- For a score matrix `l`, the refined incompatibility of sites `i` and `j`:
`l i j - (|χ_i| - 1) - (|χ_j| - 1)` in the integers, where `|χ_i|` is the number of distinct
observed states at site `i`. With `l` the joint maximum-parsimony score this is the refined
incompatibility score. -/
def refinedIncompatibility {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) (l : Fin m → Fin m → ℕ) (i j : Fin m) : ℤ :=
  (l i j : ℤ) - (observedStateCount (χ · i) - 1) -
    (observedStateCount (χ · j) - 1)

/-- A site is parsimony informative when two distinct states each occur in at least
two sampled sequences. -/
def ParsimonyInformative {N : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → S) : Prop :=
  ∃ a b : S, a ≠ b ∧
    2 ≤ (Finset.univ.filter fun x => χ x = a).card ∧
    2 ≤ (Finset.univ.filter fun x => χ x = b).card

/-- Retain precisely the informative alignment positions. -/
def informativeSites {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => ParsimonyInformative (χ · i)

/-- Enumerate informative positions increasingly, preserving alignment order. -/
def informativePosition {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) : Fin (informativeSites χ).card → Fin m :=
  fun i => ((informativeSites χ).orderIsoOfFin rfl i).val

/-- The refined incompatibility matrix on the informative sites in alignment order. -/
def incompatibilityMatrix {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) (l : Fin m → Fin m → ℕ) :
    Fin (informativeSites χ).card → Fin (informativeSites χ).card → ℤ :=
  fun i j => refinedIncompatibility χ l (informativePosition χ i) (informativePosition χ j)

/-- The proportion of informative sites among the alignment's `m` positions. -/
def informativeProportion (n m : ℕ) : ℝ := (n : ℝ) / (m : ℝ)

/-- `min (max ⌊w * (n / m)⌋₊ 1) (n - 1)`: the window width `w` (in bases) times the informative
proportion `n / m`, floored and clamped to `[1, n - 1]`. The source sets `k = w q` with no rounding
rule. Used with `n ≥ 2` and `0 ≤ w`, where the natural floor is the integer floor. -/
def integerWindow (n m : ℕ) (w : ℝ) : ℕ :=
  min (max ⌊w * informativeProportion n m⌋₊ 1) (n - 1)

/-- Pairs in the first `k` upper off-diagonals. Zero-based indexing preserves the
ordered differences in the one-based formula. -/
def windowPairs (n k : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ p.2.val - p.1.val ≤ k

/-- For an `n × n` integer matrix `M` and a window `k`: `2 / (k (2n - k - 1)) * ∑ M i j` over the
pairs `i < j` with `j - i ≤ k` (division and denominator subtraction in `ℝ`). -/
def pairwiseHomoplasyIndex {n : ℕ} (M : Fin n → Fin n → ℤ) (k : ℕ) : ℝ :=
  2 / ((k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1)) *
    ∑ p ∈ windowPairs n k, (M p.1 p.2 : ℝ)

/-! ### Changes along a unit-cost tree -/

section Changes

variable {N : ℕ} {S : Type*} [DecidableEq S]

/-- The number of edges of `unitTree t` whose two ends carry different states, for the root state
`a` and the labeling `x` of the other vertices. -/
private def chg : (t : PlaneTree (Fin N)) → S → Labeling (unitTree (S := S) t) → ℕ
  | .leaf _, _, _ => 0
  | .node l r, a, z =>
    ((if a = z.1.1 then 0 else 1) + chg l z.1.1 z.1.2) +
      ((if a = z.2.1 then 0 else 1) + chg r z.2.1 z.2.2)

private theorem edgeCost_unitTree : ∀ (t : PlaneTree (Fin N)) (a : S)
    (x : Labeling (unitTree (S := S) t)), edgeCost (unitTree t) a x = (chg t a x : WithTop ℕ)
  | .leaf _, _, _ => rfl
  | .node l r, a, z => by
    have hl := edgeCost_unitTree l z.1.1 z.1.2
    have hr := edgeCost_unitTree r z.2.1 z.2.2
    change (MinTropical.untrop (unitCost a z.1.1) + edgeCost (unitTree l) z.1.1 z.1.2) +
        (MinTropical.untrop (unitCost a z.2.1) + edgeCost (unitTree r) z.2.1 z.2.2) =
      ((((if a = z.1.1 then 0 else 1) + chg l z.1.1 z.1.2) +
        ((if a = z.2.1 then 0 else 1) + chg r z.2.1 z.2.2) : ℕ) : WithTop ℕ)
    rw [hl, hr]
    simp only [unitCost, MinTropical.untrop_trop]
    split_ifs <;> simp

/-- The states that `x` and the root state `a` give to the vertices of `unitTree t`. -/
private def vstates : (t : PlaneTree (Fin N)) → S → Labeling (unitTree (S := S) t) → Finset S
  | .leaf _, a, _ => {a}
  | .node l r, a, z => insert a (vstates l z.1.1 z.1.2 ∪ vstates r z.2.1 z.2.2)

private theorem self_mem_vstates : ∀ (t : PlaneTree (Fin N)) (a : S)
    (x : Labeling (unitTree (S := S) t)), a ∈ vstates t a x
  | .leaf _, _, _ => Finset.mem_singleton_self _
  | .node _ _, _, _ => Finset.mem_insert_self _ _

private theorem card_insert_le_ite {s : Finset S} {a b : S} (hb : b ∈ s) :
    (insert a s).card ≤ (if a = b then 0 else 1) + s.card := by
  split_ifs with h
  · subst h
    rw [Finset.insert_eq_of_mem hb]
    omega
  · have := Finset.card_insert_le a s
    omega

/-- At most one more state than changes: a tree with `c` changing edges carries at most `c + 1`
states. -/
private theorem card_vstates_le : ∀ (t : PlaneTree (Fin N)) (a : S)
    (x : Labeling (unitTree (S := S) t)), (vstates t a x).card ≤ chg t a x + 1
  | .leaf _, _, _ => by simp [vstates, chg]
  | .node l r, a, z => by
    have hl := card_vstates_le l z.1.1 z.1.2
    have hr := card_vstates_le r z.2.1 z.2.2
    have h1 := card_insert_le_ite (a := a) (self_mem_vstates l z.1.1 z.1.2)
    have h2 := card_insert_le_ite (a := a) (self_mem_vstates r z.2.1 z.2.2)
    have hu := Finset.card_union_add_card_inter (insert a (vstates l z.1.1 z.1.2))
      (insert a (vstates r z.2.1 z.2.2))
    have hi : 1 ≤ (insert a (vstates l z.1.1 z.1.2) ∩ insert a (vstates r z.2.1 z.2.2)).card :=
      Finset.card_pos.2 ⟨a, by simp⟩
    change (insert a (vstates l z.1.1 z.1.2 ∪ vstates r z.2.1 z.2.2)).card ≤
      ((if a = z.1.1 then 0 else 1) + chg l z.1.1 z.1.2) +
        ((if a = z.2.1 then 0 else 1) + chg r z.2.1 z.2.2) + 1
    rw [Finset.insert_union_distrib]
    omega

/-- A labeling that agrees with `σ` gives every leaf its observed state. -/
private theorem mem_vstates_of_agrees (σ : Fin N → S) : ∀ (t : PlaneTree (Fin N)) (a : S)
    (x : Labeling (unitTree (S := S) t)), Agrees σ (unitTree t) a x →
      ∀ v ∈ t.leaves, σ v ∈ vstates t a x
  | .leaf u, a, x, h, v, hv => by
    have h' : a = σ u := h
    have hv' : v = u := by simpa [PlaneTree.leaves] using hv
    subst hv'
    rw [← h']
    exact Finset.mem_singleton_self a
  | .node l r, a, z, h, v, hv => by
    have h' : Agrees σ (unitTree l) z.1.1 z.1.2 ∧ Agrees σ (unitTree r) z.2.1 z.2.2 := h
    have hv' : v ∈ l.leaves + r.leaves := hv
    change σ v ∈ insert a (vstates l z.1.1 z.1.2 ∪ vstates r z.2.1 z.2.2)
    rcases Multiset.mem_add.1 hv' with hv'' | hv''
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (mem_vstates_of_agrees σ l _ _ h'.1 v hv''))
    · exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (mem_vstates_of_agrees σ r _ _ h'.2 v hv''))

/-- The pairs of states that two labelings, with root states `a` and `b`, give to the vertices of
`unitTree t`. -/
private def vpairs : (t : PlaneTree (Fin N)) → S → Labeling (unitTree (S := S) t) → S →
    Labeling (unitTree (S := S) t) → Finset (S × S)
  | .leaf _, a, _, b, _ => {(a, b)}
  | .node l r, a, x, b, y =>
    insert (a, b) (vpairs l x.1.1 x.1.2 y.1.1 y.1.2 ∪ vpairs r x.2.1 x.2.2 y.2.1 y.2.2)

private theorem self_mem_vpairs : ∀ (t : PlaneTree (Fin N)) (a : S)
    (x : Labeling (unitTree (S := S) t)) (b : S) (y : Labeling (unitTree (S := S) t)),
      (a, b) ∈ vpairs t a x b y
  | .leaf _, _, _, _, _ => Finset.mem_singleton_self _
  | .node _ _, _, _, _, _ => Finset.mem_insert_self _ _

private theorem card_insert_pair_le {s : Finset (S × S)} {a b a' b' : S} (h : (a', b') ∈ s) :
    (insert (a, b) s).card ≤ (if a = a' then 0 else 1) + (if b = b' then 0 else 1) + s.card := by
  by_cases hab : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := hab
    rw [Finset.insert_eq_of_mem h]
    omega
  · have := Finset.card_insert_le (a, b) s
    split_ifs with h1 h2 <;> first | omega | exact absurd ⟨h1, h2⟩ hab

/-- Two labelings with `c` and `d` changing edges carry at most `c + d + 1` pairs of states. -/
private theorem card_vpairs_le : ∀ (t : PlaneTree (Fin N)) (a : S)
    (x : Labeling (unitTree (S := S) t)) (b : S) (y : Labeling (unitTree (S := S) t)),
      (vpairs t a x b y).card ≤ chg t a x + chg t b y + 1
  | .leaf _, _, _, _, _ => by simp [vpairs, chg]
  | .node l r, a, x, b, y => by
    have hl := card_vpairs_le l x.1.1 x.1.2 y.1.1 y.1.2
    have hr := card_vpairs_le r x.2.1 x.2.2 y.2.1 y.2.2
    have h1 := card_insert_pair_le (a := a) (b := b) (self_mem_vpairs l x.1.1 x.1.2 y.1.1 y.1.2)
    have h2 := card_insert_pair_le (a := a) (b := b) (self_mem_vpairs r x.2.1 x.2.2 y.2.1 y.2.2)
    have hu := Finset.card_union_add_card_inter (insert (a, b) (vpairs l x.1.1 x.1.2 y.1.1 y.1.2))
      (insert (a, b) (vpairs r x.2.1 x.2.2 y.2.1 y.2.2))
    have hi : 1 ≤ (insert (a, b) (vpairs l x.1.1 x.1.2 y.1.1 y.1.2) ∩
        insert (a, b) (vpairs r x.2.1 x.2.2 y.2.1 y.2.2)).card :=
      Finset.card_pos.2 ⟨(a, b), by simp⟩
    change (insert (a, b)
        (vpairs l x.1.1 x.1.2 y.1.1 y.1.2 ∪ vpairs r x.2.1 x.2.2 y.2.1 y.2.2)).card ≤
      (((if a = x.1.1 then 0 else 1) + chg l x.1.1 x.1.2) +
        ((if a = x.2.1 then 0 else 1) + chg r x.2.1 x.2.2)) +
      (((if b = y.1.1 then 0 else 1) + chg l y.1.1 y.1.2) +
        ((if b = y.2.1 then 0 else 1) + chg r y.2.1 y.2.2)) + 1
    rw [Finset.insert_union_distrib]
    omega

/-- Two labelings that agree with `σ` and `ψ` give every leaf its pair of observed states. -/
private theorem mem_vpairs_of_agrees (σ ψ : Fin N → S) : ∀ (t : PlaneTree (Fin N)) (a : S)
    (x : Labeling (unitTree (S := S) t)) (b : S) (y : Labeling (unitTree (S := S) t)),
      Agrees σ (unitTree t) a x → Agrees ψ (unitTree t) b y →
        ∀ v ∈ t.leaves, (σ v, ψ v) ∈ vpairs t a x b y
  | .leaf u, a, x, b, y, hx, hy, v, hv => by
    have hx' : a = σ u := hx
    have hy' : b = ψ u := hy
    have hv' : v = u := by simpa [PlaneTree.leaves] using hv
    subst hv'
    rw [← hx', ← hy']
    exact Finset.mem_singleton_self (a, b)
  | .node l r, a, x, b, y, hx, hy, v, hv => by
    have hx' : Agrees σ (unitTree l) x.1.1 x.1.2 ∧ Agrees σ (unitTree r) x.2.1 x.2.2 := hx
    have hy' : Agrees ψ (unitTree l) y.1.1 y.1.2 ∧ Agrees ψ (unitTree r) y.2.1 y.2.2 := hy
    have hv' : v ∈ l.leaves + r.leaves := hv
    change (σ v, ψ v) ∈
      insert (a, b) (vpairs l x.1.1 x.1.2 y.1.1 y.1.2 ∪ vpairs r x.2.1 x.2.2 y.2.1 y.2.2)
    rcases Multiset.mem_add.1 hv' with hv'' | hv''
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (mem_vpairs_of_agrees σ ψ l _ _ _ _ hx'.1 hy'.1 v hv''))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (mem_vpairs_of_agrees σ ψ r _ _ _ _ hx'.2 hy'.2 v hv''))

end Changes

/-! ### Caterpillar trees -/

section Caterpillar

variable {N : ℕ} {S : Type*} [DecidableEq S]

/-- The caterpillar with leaves `x :: ℓ` from left to right. -/
private def cat : Fin N → List (Fin N) → PlaneTree (Fin N)
  | x, [] => .leaf x
  | x, y :: rest => .node (.leaf x) (cat y rest)

private theorem leaves_cat : ∀ (x : Fin N) (ℓ : List (Fin N)),
    (cat x ℓ).leaves = ((x :: ℓ : List (Fin N)) : Multiset (Fin N))
  | _, [] => rfl
  | x, y :: rest => by
    change ({x} : Multiset (Fin N)) + (cat y rest).leaves = _
    rw [leaves_cat y rest]
    simp

/-- The labeling of a caterpillar that gives each vertex the state `f` of its leftmost leaf. -/
private def catLab (f : Fin N → S) : (x : Fin N) → (ℓ : List (Fin N)) →
    Labeling (unitTree (S := S) (cat x ℓ))
  | _, [] => PUnit.unit
  | x, y :: rest => ((f x, PUnit.unit), (f y, catLab f y rest))

/-- The number of neighbours with different `f` values in the list `x :: ℓ`. -/
private def brk (f : Fin N → S) : Fin N → List (Fin N) → ℕ
  | _, [] => 0
  | x, y :: rest => (if f x = f y then 0 else 1) + brk f y rest

private theorem chg_catLab (f : Fin N → S) : ∀ (x : Fin N) (ℓ : List (Fin N)),
    chg (cat x ℓ) (f x) (catLab f x ℓ) = brk f x ℓ
  | _, [] => rfl
  | x, y :: rest => by
    change ((if f x = f x then 0 else 1) + 0) +
        ((if f x = f y then 0 else 1) + chg (cat y rest) (f y) (catLab f y rest)) = _
    rw [chg_catLab f y rest]
    simp [brk]

private theorem agrees_catLab (f : Fin N → S) : ∀ (x : Fin N) (ℓ : List (Fin N)),
    Agrees f (unitTree (cat x ℓ)) (f x) (catLab f x ℓ)
  | _, [] => rfl
  | _, y :: rest => ⟨rfl, agrees_catLab f y rest⟩

private theorem brk_eq_zero (f : Fin N → S) (u : S) : ∀ (x : Fin N) (ℓ : List (Fin N)),
    f x = u → (∀ y ∈ ℓ, f y = u) → brk f x ℓ = 0
  | _, [], _, _ => rfl
  | x, y :: rest, hx, hℓ => by
    have hy : f y = u := hℓ y (List.mem_cons_self ..)
    have := brk_eq_zero f u y rest hy fun z hz => hℓ z (List.mem_cons_of_mem _ hz)
    simp [brk, hx, hy, this]

private theorem brk_append_le_one (f : Fin N → S) (u v : S) : ∀ (x : Fin N) (ℓ₁ ℓ₂ : List (Fin N)),
    f x = u → (∀ y ∈ ℓ₁, f y = u) → (∀ y ∈ ℓ₂, f y = v) → brk f x (ℓ₁ ++ ℓ₂) ≤ 1
  | _, [], [], _, _, _ => by simp [brk]
  | x, [], y :: rest, _, _, h₂ => by
    have hy : f y = v := h₂ y (List.mem_cons_self ..)
    have := brk_eq_zero f v y rest hy fun z hz => h₂ z (List.mem_cons_of_mem _ hz)
    simp only [List.nil_append, brk, this]
    split_ifs <;> omega
  | x, y :: rest, ℓ₂, hx, h₁, h₂ => by
    have hy : f y = u := h₁ y (List.mem_cons_self ..)
    have := brk_append_le_one f u v y rest ℓ₂ hy (fun z hz => h₁ z (List.mem_cons_of_mem _ hz)) h₂
    simp only [List.cons_append, brk, hx, hy, ite_true]
    omega

/-- `brk` on a whole list. -/
private def brkL (f : Fin N → S) : List (Fin N) → ℕ
  | [] => 0
  | x :: ℓ => brk f x ℓ

private theorem brkL_append_le_one (f : Fin N → S) (u v : S) (ℓ₁ ℓ₂ : List (Fin N))
    (h₁ : ∀ y ∈ ℓ₁, f y = u) (h₂ : ∀ y ∈ ℓ₂, f y = v) : brkL f (ℓ₁ ++ ℓ₂) ≤ 1 := by
  rcases ℓ₁ with _ | ⟨x, rest⟩
  · rcases ℓ₂ with _ | ⟨y, rest⟩
    · simp [brkL]
    · simp only [List.nil_append, brkL]
      rw [brk_eq_zero f v y rest (h₂ y (List.mem_cons_self ..))
        fun z hz => h₂ z (List.mem_cons_of_mem _ hz)]
      omega
  · exact brk_append_le_one f u v x rest ℓ₂ (h₁ x (List.mem_cons_self ..))
      (fun z hz => h₁ z (List.mem_cons_of_mem _ hz)) h₂

end Caterpillar

/-! ### Joint histories -/

section Histories

variable {N : ℕ} {S : Type*} [DecidableEq S]

private theorem mem_jointHistoryCosts_cat (σ ψ : Fin N → S) (x₀ : Fin N) (rest : List (Fin N))
    (h : ((x₀ :: rest : List (Fin N)) : Multiset (Fin N)) = (Finset.univ : Finset (Fin N)).val) :
    (brk σ x₀ rest, brk ψ x₀ rest) ∈ jointHistoryCosts σ ψ :=
  ⟨⟨cat x₀ rest, (leaves_cat x₀ rest).trans h⟩, σ x₀, ψ x₀, catLab σ x₀ rest, catLab ψ x₀ rest,
    agrees_catLab σ x₀ rest, agrees_catLab ψ x₀ rest,
    by rw [edgeCost_unitTree, chg_catLab], by rw [edgeCost_unitTree, chg_catLab]⟩

private theorem exists_list (hN : 0 < N) : ∃ (x₀ : Fin N) (rest : List (Fin N)),
    ((x₀ :: rest : List (Fin N)) : Multiset (Fin N)) = (Finset.univ : Finset (Fin N)).val := by
  rcases h : (Finset.univ : Finset (Fin N)).toList with _ | ⟨x₀, rest⟩
  · have : (Finset.univ : Finset (Fin N)) = ∅ := Finset.toList_eq_nil.1 h
    exact absurd (this ▸ Finset.mem_univ (⟨0, hN⟩ : Fin N)) (Finset.notMem_empty _)
  · exact ⟨x₀, rest, by rw [← h, Finset.coe_toList]⟩

private theorem jointMutationTotals_nonempty (hN : 0 < N) (σ ψ : Fin N → S) :
    (jointMutationTotals σ ψ).Nonempty := by
  obtain ⟨x₀, rest, h⟩ := exists_list hN
  exact ⟨_, _, mem_jointHistoryCosts_cat σ ψ x₀ rest h, rfl⟩

private theorem observedStateCount_pos (hN : 0 < N) (σ : Fin N → S) :
    1 ≤ observedStateCount σ :=
  Finset.card_pos.2 ⟨σ ⟨0, hN⟩, Finset.mem_image_of_mem σ (Finset.mem_univ _)⟩

/-- Every labeling that agrees with `σ` on a tree with all the taxa changes state at least
`observedStateCount σ - 1` times. -/
private theorem observedStateCount_le (σ : Fin N → S)
    (t : PlaneTree.On (Finset.univ : Finset (Fin N))) (a : S)
    (x : Labeling (unitTree (S := S) t.val)) (h : Agrees σ (unitTree t.val) a x) :
    observedStateCount σ ≤ chg t.val a x + 1 := by
  refine le_trans (Finset.card_le_card ?_) (card_vstates_le t.val a x)
  intro s hs
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
  exact mem_vstates_of_agrees σ t.val a x h v (by rw [t.2]; exact Finset.mem_univ v)

private theorem le_of_mem_jointHistoryCosts {σ ψ : Fin N → S} {c : ℕ × ℕ}
    (hc : c ∈ jointHistoryCosts σ ψ) :
    observedStateCount σ - 1 ≤ c.1 ∧ observedStateCount ψ - 1 ≤ c.2 := by
  obtain ⟨t, a, b, x, y, hx, hy, ex, ey⟩ := hc
  rw [edgeCost_unitTree] at ex ey
  have e1 : chg t.val a x = c.1 := by exact_mod_cast ex
  have e2 : chg t.val b y = c.2 := by exact_mod_cast ey
  have := observedStateCount_le σ t a x hx
  have := observedStateCount_le ψ t b y hy
  omega

private theorem brk_le_observedStateCount (σ : Fin N → S) (x₀ : Fin N) (rest : List (Fin N))
    (h1 : brk σ x₀ rest ≤ 1) : brk σ x₀ rest ≤ observedStateCount σ - 1 := by
  by_cases hc : ∀ y ∈ rest, σ y = σ x₀
  · rw [brk_eq_zero σ (σ x₀) x₀ rest rfl hc]
    exact Nat.zero_le _
  · push Not at hc
    obtain ⟨y, -, hne⟩ := hc
    have hsub : ({σ x₀, σ y} : Finset S) ⊆ Finset.univ.image σ := by
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Finset.mem_image_of_mem σ (Finset.mem_univ _)
      · rw [Finset.mem_singleton.1 hs]
        exact Finset.mem_image_of_mem σ (Finset.mem_univ _)
    have h2 : 2 ≤ observedStateCount σ := by
      have := Finset.card_le_card hsub
      rw [Finset.card_pair (Ne.symm hne)] at this
      exact this
    omega

/-- Three blocks of taxa, in this order, for two binary characters that miss the pair of
states `(b₀, c₀)`. -/
private theorem exists_blocks (bσ bψ : Fin N → Bool) (b₀ c₀ : Bool)
    (hmiss : ∀ x, ¬(bσ x = b₀ ∧ bψ x = c₀)) :
    ∃ L1 L2 L3 : List (Fin N),
      ((L1 ++ L2 ++ L3 : List (Fin N)) : Multiset (Fin N)) = (Finset.univ : Finset (Fin N)).val ∧
      (∀ x ∈ L1, bσ x = !b₀ ∧ bψ x = c₀) ∧ (∀ x ∈ L2, bσ x = !b₀ ∧ bψ x = !c₀) ∧
      (∀ x ∈ L3, bσ x = b₀ ∧ bψ x = !c₀) := by
  refine ⟨(Finset.univ.filter fun x => bσ x = !b₀ ∧ bψ x = c₀).toList,
    (Finset.univ.filter fun x => bσ x = !b₀ ∧ bψ x = !c₀).toList,
    (Finset.univ.filter fun x => bσ x = b₀ ∧ bψ x = !c₀).toList, ?_, ?_, ?_, ?_⟩
  · rw [Multiset.Nodup.ext (Multiset.coe_nodup.2 ?_) Finset.univ.nodup]
    · intro x
      simp only [Multiset.mem_coe, List.mem_append, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_val, iff_true]
      have := hmiss x
      cases hσx : bσ x <;> cases hψx : bψ x <;> cases b₀ <;> cases c₀ <;> simp_all
    · refine List.Nodup.append (List.Nodup.append (Finset.nodup_toList _)
        (Finset.nodup_toList _) ?_) (Finset.nodup_toList _) ?_
      · intro x h1 h2
        simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        cases c₀ <;> simp_all
      · intro x h1 h2
        simp only [List.mem_append, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
          true_and] at h1 h2
        cases b₀ <;> cases c₀ <;> simp_all
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx
  · intro x hx
    simpa using hx

/-- **Compatibility of two binary characters.** For characters encoded by two distinct states,
joint compatibility is the absence of the four gametes. -/
private theorem jointCompatible_iff_not_fourGametes (hN : 0 < N) (σ ψ : Fin N → S)
    (bσ bψ : Fin N → Bool) (e : Bool ↪ S) (hσ : ∀ x, σ x = e (bσ x)) (hψ : ∀ x, ψ x = e (bψ x)) :
    JointCompatible σ ψ ↔ ¬ Splits.FourGametes bσ bψ := by
  have obs_le_two : ∀ (f : Fin N → S) (bf : Fin N → Bool), (∀ x, f x = e (bf x)) →
      observedStateCount f ≤ 2 := by
    intro f bf hf
    have hsub : Finset.univ.image f ⊆ ({e true, e false} : Finset S) := by
      intro s hs
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs
      rw [hf v]
      cases bf v <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  constructor
  · rintro ⟨t, a, b, x, y, hx, hy, ex, ey⟩ hfour
    rw [edgeCost_unitTree] at ex ey
    have e1 : chg t.val a x = observedStateCount σ - 1 := by exact_mod_cast ex
    have e2 : chg t.val b y = observedStateCount ψ - 1 := by exact_mod_cast ey
    have hle := card_vpairs_le t.val a x b y
    have h2σ := obs_le_two σ bσ hσ
    have h2ψ := obs_le_two ψ bψ hψ
    have hsub : (Finset.univ : Finset (Bool × Bool)).image (fun p => (e p.1, e p.2)) ⊆
        vpairs t.val a x b y := by
      intro q hq
      obtain ⟨⟨c, d⟩, -, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨v, hv1, hv2⟩ := hfour c d
      have := mem_vpairs_of_agrees σ ψ t.val a x b y hx hy v (by rw [t.2]; exact Finset.mem_univ v)
      rwa [hσ v, hψ v, hv1, hv2] at this
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.injective h.1) (e.injective h.2))] at hcard
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at hcard
    omega
  · intro hnot
    have hmiss : ∃ b₀ c₀ : Bool, ∀ x, ¬(bσ x = b₀ ∧ bψ x = c₀) := by
      by_contra hall
      push Not at hall
      exact hnot hall
    obtain ⟨b₀, c₀, hmiss⟩ := hmiss
    obtain ⟨L1, L2, L3, hL, h1, h2, h3⟩ := exists_blocks bσ bψ b₀ c₀ hmiss
    rcases hℓ : L1 ++ L2 ++ L3 with _ | ⟨x₀, rest⟩
    · rw [hℓ] at hL
      have : (Finset.univ : Finset (Fin N)).val = 0 := hL.symm
      exact absurd (Finset.mem_univ (⟨0, hN⟩ : Fin N)) (by simp [← Finset.mem_val, this])
    rw [hℓ] at hL
    have hmem := mem_jointHistoryCosts_cat σ ψ x₀ rest hL
    have hlow := le_of_mem_jointHistoryCosts hmem
    have hσ1 : brk σ x₀ rest ≤ 1 := by
      have := brkL_append_le_one σ (e !b₀) (e b₀) (L1 ++ L2) L3
        (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · rw [hσ y, (h1 y hy).1]
          · rw [hσ y, (h2 y hy).1])
        (fun y hy => by rw [hσ y, (h3 y hy).1])
      rwa [hℓ] at this
    have hψ1 : brk ψ x₀ rest ≤ 1 := by
      have := brkL_append_le_one ψ (e c₀) (e !c₀) L1 (L2 ++ L3)
        (fun y hy => by rw [hψ y, (h1 y hy).2])
        (fun y hy => by
          rcases List.mem_append.1 hy with hy | hy
          · rw [hψ y, (h2 y hy).2]
          · rw [hψ y, (h3 y hy).2])
      rwa [← List.append_assoc, hℓ] at this
    have hσ2 := brk_le_observedStateCount σ x₀ rest hσ1
    have hψ2 := brk_le_observedStateCount ψ x₀ rest hψ1
    have hp : (brk σ x₀ rest, brk ψ x₀ rest) =
        (observedStateCount σ - 1, observedStateCount ψ - 1) := by
      simp only [Prod.mk.injEq] at hlow ⊢
      omega
    unfold JointCompatible
    rw [← hp]
    exact hmem

/-- The facts of `refinedIncompatibilityAndPhi` for one pair of sites. -/
private theorem pair_facts (hN : 0 < N) (σ ψ : Fin N → S) :
    IsLeast (jointMutationTotals σ ψ) (sInf (jointMutationTotals σ ψ)) ∧
      (observedStateCount σ - 1) + (observedStateCount ψ - 1) ≤ sInf (jointMutationTotals σ ψ) ∧
      0 ≤ ((sInf (jointMutationTotals σ ψ) : ℕ) : ℤ) - (observedStateCount σ - 1) -
        (observedStateCount ψ - 1) ∧
      (JointCompatible σ ψ ↔ ((sInf (jointMutationTotals σ ψ) : ℕ) : ℤ) -
        (observedStateCount σ - 1) - (observedStateCount ψ - 1) = 0) ∧
      IsLeast (jointHomoplasyTotals σ ψ) (((sInf (jointMutationTotals σ ψ) : ℕ) : ℤ) -
        (observedStateCount σ - 1) - (observedStateCount ψ - 1)) ∧
      (∀ (bσ bψ : Fin N → Bool) (e : Bool ↪ S), (∀ x, σ x = e (bσ x)) → (∀ x, ψ x = e (bψ x)) →
        (((sInf (jointMutationTotals σ ψ) : ℕ) : ℤ) - (observedStateCount σ - 1) -
          (observedStateCount ψ - 1) = 0 ↔ ¬ Splits.FourGametes bσ bψ)) := by
  set L := sInf (jointMutationTotals σ ψ) with hL
  have hleast : IsLeast (jointMutationTotals σ ψ) L :=
    ⟨Nat.sInf_mem (jointMutationTotals_nonempty hN σ ψ), fun c hc => Nat.sInf_le hc⟩
  have hσ1 := observedStateCount_pos hN σ
  have hψ1 := observedStateCount_pos hN ψ
  have hlow : ∀ c ∈ jointMutationTotals σ ψ,
      observedStateCount σ - 1 + (observedStateCount ψ - 1) ≤ c := by
    rintro c ⟨p, hp, rfl⟩
    have := le_of_mem_jointHistoryCosts hp
    omega
  have hbound := hlow L hleast.1
  have hcompat : JointCompatible σ ψ ↔
      (L : ℤ) - (observedStateCount σ - 1) - (observedStateCount ψ - 1) = 0 := by
    constructor
    · intro h
      have : L ≤ observedStateCount σ - 1 + (observedStateCount ψ - 1) := hleast.2 ⟨_, h, rfl⟩
      omega
    · intro h
      obtain ⟨p, hp, hpL⟩ := hleast.1
      have := le_of_mem_jointHistoryCosts hp
      have hp' : p = (observedStateCount σ - 1, observedStateCount ψ - 1) := by
        refine Prod.ext ?_ ?_ <;> simp only <;> omega
      unfold JointCompatible
      rw [← hp']
      exact hp
  refine ⟨hleast, hbound, by omega, hcompat, ⟨⟨L, hleast.1, rfl⟩, ?_⟩, ?_⟩
  · rintro h ⟨c, hc, rfl⟩
    have := hleast.2 hc
    omega
  · intro bσ bψ e hσ hψ
    rw [← hcompat]
    exact jointCompatible_iff_not_fourGametes hN σ ψ bσ bψ e hσ hψ

end Histories

/-! ### The window of the PHI statistic -/

private theorem card_fiber (n k d : ℕ) (hd1 : 1 ≤ d) (hdk : d ≤ k) (hkn : k < n) :
    ((windowPairs n k).filter (fun p => p.2.val - p.1.val = d)).card = n - d := by
  have h : (windowPairs n k).filter (fun p => p.2.val - p.1.val = d) =
      (Finset.univ : Finset (Fin (n - d))).image
        (fun i => ((⟨i.val, by have := i.isLt; omega⟩ : Fin n),
          (⟨i.val + d, by have := i.isLt; omega⟩ : Fin n))) := by
    ext ⟨a, b⟩
    simp only [windowPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hab, hk⟩, hd⟩
      rw [Fin.lt_def] at hab
      exact ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp only; omega)⟩
    · rintro ⟨i, rfl, rfl⟩
      simp only [Fin.lt_def]
      omega
  rw [h, Finset.card_image_of_injective _ (fun i j hij => by
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hij
    exact Fin.ext hij.1)]
  simp

private theorem card_windowPairs (n k : ℕ) (hk : k < n) :
    ((windowPairs n k).card : ℝ) = ∑ d ∈ Finset.Icc 1 k, ((n - d : ℕ) : ℝ) := by
  rw [← Nat.cast_sum]
  congr 1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : Fin n × Fin n => p.2.val - p.1.val)
    (t := Finset.Icc 1 k) ?_]
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mem_Icc] at hd
    exact card_fiber n k d hd.1 hd.2 hk
  · intro p hp
    simp only [Finset.mem_coe, windowPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.lt_def, Finset.mem_Icc] at hp ⊢
    omega

private theorem sum_Icc_sub (n : ℕ) : ∀ k, k ≤ n →
    ∑ d ∈ Finset.Icc 1 k, ((n - d : ℕ) : ℝ) = (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) / 2
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_sub n k (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring

/-- **Refined incompatibility, the binary four-gamete criterion and the PHI index.** For a finite
alignment with at least one sampled sequence and at least two informative sites, construct the joint
maximum-parsimony scores over rooted binary trees whose leaves are the sampled sequences, each once,
with unit costs. Both sites share a topology, and their mutation counts are added. The score is at
least the sum of their observed state counts minus two. Its excess is nonnegative, vanishes exactly
for compatible characters, and is the minimum homoplasy count among histories without
recombination. For two characters whose states lie in one set of two distinct states, zero excess
is also equivalent to the two characters not showing all four gametes.

Retain exactly the informative sites in alignment order. For a window width $w$ in bases and the
informative proportion $q = n / m$, use the integer window
$k = \min\{\max\{\lfloor wq \rfloor, 1\}, n - 1\}$. Then $1 \le k < n$, and the PHI formula is the
mean of the refined incompatibility matrix over the pairs $i < j$ of informative sites with
$j - i \le k$. Their count is $\sum_{d=1}^{k} (n - d) = k(2n - k - 1)/2$.

Source: T. C. Bruen, H. Philippe and D. Bryant, "A Simple and Robust Statistical Test for
Detecting the Presence of Recombination", Genetics 172 (2006), 2665–2681,
https://doi.org/10.1534/genetics.105.048975, Methods: "Compatibility and incompatibility" for the
joint score, its bound, the refined incompatibility score, compatibility, the minimum number of
homoplasies (credited there to Penny and Hendy 1986), the four-gamete test (credited there to
Le Quesne 1969), the informative sites and the matrix; "Test statistic ($\Phi_w$)" for $k = wq$ and
$\Phi_w$ with its normalizing factor $k(2n - k - 1)/2$. The integer window is introduced here;
$1 \le k < n$, the count of the pairs and the proofs are derived here. -/
def refinedIncompatibilityAndPhi {N m : ℕ} {S : Type*} [DecidableEq S]
    (χ : Fin N → Fin m → S) (hN : 0 < N) (hn : 2 ≤ (informativeSites χ).card) (w : ℝ) :
    {l : Fin m → Fin m → ℕ //
      (∀ i j,
        IsLeast (jointMutationTotals (χ · i) (χ · j)) (l i j) ∧
        (observedStateCount (χ · i) - 1) + (observedStateCount (χ · j) - 1) ≤ l i j ∧
        0 ≤ refinedIncompatibility χ l i j ∧
        (JointCompatible (χ · i) (χ · j) ↔ refinedIncompatibility χ l i j = 0) ∧
        IsLeast (jointHomoplasyTotals (χ · i) (χ · j))
          (refinedIncompatibility χ l i j) ∧
        (∀ (B : Fin N → Fin m → Bool) (e : Bool ↪ S),
          (∀ x, χ x i = e (B x i)) → (∀ x, χ x j = e (B x j)) →
          (refinedIncompatibility χ l i j = 0 ↔
            ¬Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan.FourGametes B i j))) ∧
      (let n := (informativeSites χ).card
       let k := integerWindow n m w
       let M := incompatibilityMatrix χ l
       1 ≤ k ∧ k < n ∧
       ((windowPairs n k).card : ℝ) = ∑ d ∈ Finset.Icc 1 k, ((n - d : ℕ) : ℝ) ∧
       (∑ d ∈ Finset.Icc 1 k, ((n - d : ℕ) : ℝ)) =
         (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) / 2 ∧
       pairwiseHomoplasyIndex M k =
         (∑ p ∈ windowPairs n k, (M p.1 p.2 : ℝ)) / (windowPairs n k).card)} :=
  ⟨fun i j => sInf (jointMutationTotals (χ · i) (χ · j)), by
    refine ⟨fun i j => ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := pair_facts hN (χ · i) (χ · j)
      exact ⟨h1, h2, h3, h4, h5, fun B e hi hj => h6 (B · i) (B · j) e hi hj⟩
    · dsimp only
      have hk1 : 1 ≤ integerWindow (informativeSites χ).card m w :=
        le_min (le_max_right _ _) (by omega)
      have hkn : integerWindow (informativeSites χ).card m w < (informativeSites χ).card :=
        lt_of_le_of_lt (min_le_right _ _) (by omega)
      have hcard := card_windowPairs _ _ hkn
      have hsum := sum_Icc_sub (informativeSites χ).card _ hkn.le
      refine ⟨hk1, hkn, hcard, hsum, ?_⟩
      rw [pairwiseHomoplasyIndex, hcard, hsum, div_div_eq_mul_div, div_mul_eq_mul_div]
      ring⟩

end WantedExt.Biology.PairwiseHomoplasyWanted
