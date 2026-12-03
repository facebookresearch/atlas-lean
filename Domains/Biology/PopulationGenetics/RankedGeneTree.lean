/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.MultispeciesCoalescent
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A ranked genealogy in a dated species tree

A ranked tree specifies *which* two lineages merge at each step, not just the clades that
occur. We use the random-joining encoding of unordered pairs on labeled leaves. Both histories
run from the present towards the root (the reverse of the paper's vertex numbering).

Stadler and Degnan attribute enumeration over ranked coalescent histories and the
within-interval joint density to J. H. Degnan, N. A. Rosenberg and T. Stadler, “The probability
distribution of ranked gene trees on a species tree”, Mathematical Biosciences 235 (2012),
45–55, <https://doi.org/10.1016/j.mbs.2011.10.006> (their ref. 18, Background and proof of
Theorem 3). Their forward algorithm avoids enumerating the allocations.

The reference law below follows the first jump of competing unit-rate pairs in continuous
time. It neither tabulates boundary probabilities nor uses a partial fraction expansion.

Source: T. Stadler and J. H. Degnan, “A polynomial time algorithm for calculating the
probability of a ranked gene tree given a species tree”, Algorithms for Molecular Biology
7, 7 (2012), Table 1, Theorems 1–3, Corollaries 4–5 and Remark 6.
<https://doi.org/10.1186/1748-7188-7-7>
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Finset

/-- A dated binary species tree: the successive mergers of the populations containing the
labeled leaves, and their ages in coalescent units, youngest first. -/
structure DatedTree (n : ℕ) where
  history : RankedHistory n
  age : Fin (n - 1) → ℝ
  increasing : StrictMono age
  nonneg : ∀ i, 0 ≤ age i

variable {n : ℕ}

/-- The unranked labeled tree records all clades, not the order in which disjoint clades form. -/
def topology (G : RankedHistory n) : Finset (Finset (Fin n)) :=
  (partitionsOf G).foldl (· ∪ ·) ∅

private theorem mem_fold_union (ss : List (Finset (Finset (Fin n)))) (a : Finset (Finset (Fin n)))
    (B : Finset (Fin n)) : B ∈ ss.foldl (· ∪ ·) a ↔ B ∈ a ∨ ∃ s ∈ ss, B ∈ s := by
  induction ss generalizing a with
  | nil => simp
  | cons s ss ih => simp only [List.foldl_cons, ih, mem_union, List.mem_cons]; aesop

/-- Forgetting merge times gives exactly the MSC clade set starting from singleton leaves. -/
theorem topology_eq_cladesAlong (G : RankedHistory n) :
    topology G = cladesAlong ((List.finRange n).map fun i => {i}) G (n - 1) := by
  cases n with
  | zero => rfl
  | succ k =>
    ext B
    simp only [topology, mem_fold_union, notMem_empty, false_or, partitionsOf, blocksOf,
      List.mem_map, List.mem_range, cladesAlong, Nat.add_sub_cancel, mem_biUnion,
      mem_range, mergeAlong_singletons]
    aesop

/-- The fiber of the forgetful map over a specified set of clades. -/
def rankings (n : ℕ) (U : Finset (Finset (Fin n))) : Finset (RankedHistory n) :=
  univ.filter fun G => topology G = U

/-- Number of extant gene lineages in population `z` after `q` gene mergers. -/
def occupancy (G : RankedHistory n) (q : ℕ) (z : Finset (Fin n)) : ℕ :=
  ((blocksAfter G q).filter fun B => B ⊆ z).length

/-- Each extant lineage must lie in a single population. For the next prescribed merger
this tests whether its two children are in the same population, not just whether *some*
pair can merge. -/
def fits (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) : Bool :=
  (blocksAfter G q).all fun B => P.any fun z => B ⊆ z

/-- Total hazard, including pairs whose merger would spoil the specified ranking. -/
def totalRate (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) : ℕ :=
  (P.map fun z => (occupancy G q z).choose 2).sum

/-- Minimum possible number of lineages just before the next species merger. Containment in
an extant population means the species LCA is already available; applying this to *all*
blocks after a prefix includes the time-order restriction on that prefix (Eq. 8). -/
def minimumLineages (S : DatedTree n) (G : RankedHistory n) (r : ℕ) : ℕ :=
  n - ((range n).filter fun q => fits (blocksAfter S.history r) G q).sup id

/-- Finite interval `e`: the populations after species merger `e+1` and the time until the
next one. The terminal edges contain one lineage each and contribute no interval factor. -/
def epoch (S : DatedTree n) (e : Fin (n - 2)) : List (Finset (Fin n)) × ℝ :=
  (blocksAfter S.history (e.val + 1),
    S.age ⟨e.val + 1, by omega⟩ - S.age ⟨e.val, by omega⟩)

/-- Weight for `m` specified consecutive unit-rate pair mergers in one finite epoch,
starting after `q` events of the history. The residual stretch with no event is essential.
This is the ordered waiting-time integral, not the partial-fraction formula. -/
noncomputable def intervalMass (P : List (Finset (Fin n))) (G : RankedHistory n) :
    ℕ → ℕ → ℝ → ℝ
  | q, 0, t => Real.exp (-(totalRate P G q : ℝ) * t)
  | q, m + 1, t => if q < n - 1 ∧ fits P G (q + 1) then
      ∫ u in (0 : ℝ)..t, Real.exp (-(totalRate P G q : ℝ) * u) *
        intervalMass P G (q + 1) m (t - u)
    else 0

/-- With no prescribed jump the interval factor is survival against *every* eligible pair. -/
theorem intervalMass_noJump (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) (t : ℝ) :
    intervalMass P G q 0 t = Real.exp (-(totalRate P G q : ℝ) * t) := rfl

/-- A positive number of jumps in zero elapsed time has weight zero. -/
theorem intervalMass_zero_time (P : List (Finset (Fin n))) (G : RankedHistory n) (q m : ℕ) :
    intervalMass P G q (m + 1) 0 = 0 := by simp [intervalMass]

/-- Ordered waiting-time weights are nonnegative on intervals of nonnegative duration. -/
theorem intervalMass_nonneg (P : List (Finset (Fin n))) (G : RankedHistory n) (q m : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ intervalMass P G q m t := by
  induction m generalizing q t with
  | zero => exact (Real.exp_pos _).le
  | succ m ih =>
    rw [intervalMass]
    split
    · exact intervalIntegral.integral_nonneg ht fun u hu =>
        mul_nonneg (Real.exp_pos _).le (ih _ (sub_nonneg.mpr hu.2))
    · exact le_rfl

/-- The spectral sum in Eq. 4, indexed from young to old. Reversing the list leaves the sum
unchanged. It represents a transition only on a feasible prefix, with distinct rates. -/
noncomputable def spectral (P : List (Finset (Fin n))) (G : RankedHistory n)
    (q m : ℕ) (t : ℝ) : ℝ :=
  let rate := fun j : ℕ => (totalRate P G (q + j) : ℝ)
  ∑ j ∈ range (m + 1), Real.exp (-rate j * t) / ∏ k ∈ (range (m + 1)).erase j, (rate k - rate j)

/-- The one-term spectral sum has empty denominator product, also when its rate is zero. -/
theorem spectral_noJump (P : List (Finset (Fin n))) (G : RankedHistory n) (q : ℕ) (t : ℝ) :
    spectral P G q 0 t = intervalMass P G q 0 t := by simp [spectral, intervalMass]

/-- Sum the waiting-time weights over all event allocations to successive finite intervals.
`q` mergers have already happened; the terminal payoff can select a boundary event or a
root continuation. No feasibility bounds or forward dynamic-programming table are used. -/
noncomputable def pathSum (G : RankedHistory n) (K : ℕ → ℝ) :
    List (List (Finset (Fin n)) × ℝ) → ℕ → ℝ
  | [], q => K q
  | (P, t) :: es, q => ∑ m ∈ range (n - q),
      intervalMass P G q m t * pathSum G K es (q + m)

/-- Taking the last finite epoch out of an allocation sum passes its one-interval
expectation back as the terminal payoff. This is the (unpruned) conditioning identity. -/
theorem pathSum_append_epoch (G : RankedHistory n) (K : ℕ → ℝ)
    (es : List (List (Finset (Fin n)) × ℝ)) (P : List (Finset (Fin n))) (t : ℝ) (q : ℕ) :
    pathSum G K (es ++ [(P, t)]) q = pathSum G (fun a => ∑ m ∈ range (n - a),
      intervalMass P G a m t * K (a + m)) es q := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨Q, u⟩
    simp only [List.cons_append, pathSum, ih]

/-- Nonnegative terminal payoffs have nonnegative integrated weight over nonnegative epochs. -/
theorem pathSum_nonneg (G : RankedHistory n) {K : ℕ → ℝ} (hK : ∀ a, 0 ≤ K a)
    (es : List (List (Finset (Fin n)) × ℝ)) (hs : ∀ e ∈ es, 0 ≤ e.2) (q : ℕ) :
    0 ≤ pathSum G K es q := by
  induction es generalizing q with
  | nil => exact hK q
  | cons e es ih =>
    rcases e with ⟨P, t⟩
    exact sum_nonneg fun m _ => mul_nonneg
      (intervalMass_nonneg P G q m (hs _ List.mem_cons_self))
      (ih (fun x h => hs x (List.mem_cons_of_mem _ h)) _)

/-- Disintegrate the path sum by its terminal lineage count. This is an identity of the
ordered-integral model for *any* terminal payoff; it does not assume a DP recurrence. -/
theorem pathSum_split (G : RankedHistory n) (K : ℕ → ℝ)
    (es : List (List (Finset (Fin n)) × ℝ)) (q : ℕ) (hq : q < n) :
    pathSum G K es q = ∑ ℓ ∈ Icc 1 n,
      pathSum G (fun a => if n - a = ℓ then 1 else 0) es q * K (n - ℓ) := by
  induction es generalizing q with
  | nil =>
    simp only [pathSum, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_Icc,
      show 1 ≤ n - q by omega, Nat.sub_le, and_self, ite_true]
    congr 1
    omega
  | cons e es ih =>
    rcases e with ⟨P, t⟩
    simp only [pathSum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro m hm
    have hqm : q + m < n := by have := mem_range.mp hm; omega
    rw [ih _ hqm, mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- `r` finite epochs have elapsed: all `n-ℓ` observed mergers agree with the prescribed
ranking and there are exactly `ℓ` lineages at this boundary. -/
noncomputable def boundaryMass (S : DatedTree n) (G : RankedHistory n) (r ℓ : ℕ) : ℝ :=
  pathSum G (fun q => if n - q = ℓ then 1 else 0)
    (((List.finRange (n - 2)).map (epoch S)).take r) 0

/-- At the youngest species divergence no pair has yet shared a population. -/
theorem boundaryMass_initial (S : DatedTree n) (G : RankedHistory n) (ℓ : ℕ) :
    boundaryMass S G 0 ℓ = if n = ℓ then 1 else 0 := by simp [boundaryMass, pathSum]

/-- Probability of one prescribed suffix above the root, choosing the specified unordered
pair at each jump in the single remaining population. -/
noncomputable def rootSuffix (n q : ℕ) : ℝ :=
  (∏ k ∈ Icc 2 (n - q), (k.choose 2 : ℝ))⁻¹

/-- The probability of the required remaining order is the reciprocal of the number of
ranked histories of the remaining lineages (Theorem 1, Eq. 2). -/
theorem rootSuffix_eq_inv_card (n q : ℕ) :
    rootSuffix n q = (Fintype.card (RankedHistory (n - q)) : ℝ)⁻¹ := by
  rw [rootSuffix, card_rankedHistory, Nat.cast_prod]

/-- Probability of the given ranked genealogy: integrate over its jump times in all finite
intervals, then perform its remaining pair mergers in the unbounded root population. Stadler and
Degnan (2012, Background and proof of Theorem 3) attribute the history enumeration and
interval density to Degnan, Rosenberg and Stadler (2012), their reference 18. -/
noncomputable def rankedProbability (S : DatedTree n) (G : RankedHistory n) : ℝ :=
  pathSum G (rootSuffix n) ((List.finRange (n - 2)).map (epoch S)) 0

/-- Root conditioning without pruning: integrate each terminal lineage count separately,
then multiply by the probability of its prescribed remaining history. -/
theorem rankedProbability_root_all (S : DatedTree n) (G : RankedHistory n) (hn : 0 < n) :
    rankedProbability S G = ∑ ℓ ∈ Icc 1 n,
      boundaryMass S G (n - 2) ℓ / (Fintype.card (RankedHistory ℓ) : ℝ) := by
  rw [rankedProbability, pathSum_split _ _ _ _ hn]
  apply sum_congr rfl
  intro ℓ hℓ
  have ht : ((List.finRange (n - 2)).map (epoch S)).length = n - 2 := by simp
  rw [boundaryMass, List.take_of_length_le ht.le, rootSuffix_eq_inv_card,
    Nat.sub_sub_self (mem_Icc.mp hℓ).2, div_eq_mul_inv]

/-- The model assigns nonnegative mass to each prescribed ranked history. -/
theorem rankedProbability_nonneg (S : DatedTree n) (G : RankedHistory n) :
    0 ≤ rankedProbability S G := by
  apply pathSum_nonneg
  · intro a
    exact inv_nonneg.mpr (prod_nonneg fun k _ => Nat.cast_nonneg _)
  · intro e h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact sub_nonneg.mpr (S.increasing (show (⟨j.val, by omega⟩ : Fin (n - 1)) <
      ⟨j.val + 1, by omega⟩ from by simp [Fin.lt_def])).le

/-- A feasible prefix leaves at least the LCA lower bound of lineages. -/
theorem minimumLineages_le (S : DatedTree n) (G : RankedHistory n) {r q : ℕ}
    (hq : q < n) (hf : fits (blocksAfter S.history r) G q = true) :
    minimumLineages S G r ≤ n - q := by
  exact Nat.sub_le_sub_left (Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hq, hf⟩)) n

/-- Entries of the finite forward table, indexed by lineage count. An epoch step uses only
the preceding row, the LCA bounds and the closed transition formula. The expensive
waiting-time integral used to specify the reference law does not occur here. -/
noncomputable def forwardRow (S : DatedTree n) (G : RankedHistory n) (r : ℕ) : ℕ → ℝ :=
  ((List.finRange (n - 2)).take r).foldl (fun prev e ℓ =>
    if minimumLineages S G (e.val + 1) ≤ ℓ then
      ∑ k ∈ Icc (max ℓ (minimumLineages S G e.val)) n,
        prev k * spectral (epoch S e).1 G (n - k) (k - ℓ) (epoch S e).2
    else 0) (fun ℓ => if ℓ = n then 1 else 0)

/-- The tabulated row at the root followed by the independent single-population suffix. -/
noncomputable def tableProbability (S : DatedTree n) (G : RankedHistory n) : ℝ :=
  ∑ ℓ ∈ Icc (minimumLineages S G (n - 2)) n,
    forwardRow S G (n - 2) ℓ / (Fintype.card (RankedHistory ℓ) : ℝ)

/-- Assign an internal node its branch length; terminal branches never contain two lineages. -/
def withStem (t : ℝ) : SpeciesTree n → SpeciesTree n
  | .leaf j => .leaf j
  | .node l r _ => .node l r t

/-- Decode the dated merger order into the existing branch-length species tree. A new
internal branch acquires its length (parent age minus birth age) when it next merges.
The smaller selected index is replaced and the larger deleted, exactly as in `blocksAfter`.
The root's unused stem is zero. -/
def DatedTree.toSpeciesTree (S : DatedTree n) (hn : 0 < n) : SpeciesTree n :=
  let initial := (List.finRange n).map fun j => (SpeciesTree.leaf j, (0 : ℝ))
  let defaultTree := SpeciesTree.leaf (⟨0, hn⟩ : Fin n)
  let forest := (List.finRange (n - 1)).foldl (fun bs i =>
    let p := (S.history i).1.map Fin.valEmbedding
    let a := p.min.getD 0
    let b := p.max.getD 0
    let x := bs.getD a (defaultTree, 0)
    let y := bs.getD b (defaultTree, 0)
    let t := S.age i
    let tree := SpeciesTree.node (withStem (t - x.2) x.1) (withStem (t - y.2) y.1) 0
    (bs.set a (tree, t)).eraseIdx b) initial
  (forest.getD 0 (defaultTree, 0)).1

end Domains.Biology.PopulationGenetics.RankedGeneTree
