/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Domains.Biology.CumomerCascadeEdgeCounts
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

/-!
# Isomorphic path copies in the cumomer cascade

A reaction sequence through finite pools of atom positions induces, on each positive
weight level `k` of the cumomer cascade, one directed path isomorphic to the reaction
path for each `k`-element subset of the end-to-end carried fragment. The transported
label sets are `WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.copyNode`, paired
with their pools into cumomer nodes by
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.copyVertex` and linked by the
steps' weight-conserving edges
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.stepEdges`. The carried fragment
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.carriedFragment` collects the
positions of the first pool transported end to end; its cardinality is the width. The
copies on level `k` are indexed by their initial label sets in
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.chainStarters`, and the copies
on all positive levels form
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.allChains`. Transport preserves
cardinality, is monotone and injective, and sends carried label sets into each step's
domain and each pool; these facts are recorded by the private helpers
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.card_copyNode`,
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.copyNode_mono`,
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.mem_copyNode_of_mem`,
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.copyNode_injective`,
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.carried_subset`,
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.node_subset_domain`,
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.node_subset_pool` and
`WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.mem_stepEdges`.

## Main results

* `WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted.isomorphic_paths_on_weight_levels`:
  on each positive weight level `k`, the copies are exactly the `k`-element subsets of
  the carried fragment; for `1 ≤ k ≤ s` there are `s.choose k` of them, `2 ^ s - 1` in
  total across positive levels and none on levels above `s`; through pairwise distinct
  pools the copies are pairwise node-disjoint paths, and with the last pool equal to
  the first they are closed node-disjoint cycles.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 5-7, Lemma 3 and its appendix proof.
-/

@[expose] public section

namespace WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted

/-- The transported label set at pool `i` for the level copy indexed by `T`: `T` itself at the
first pool, mapped forward by each step's atom map. A cumomer is its finite set of labeled
positions; positions outside that set are wildcards. -/
def copyNode {α : Type*} (f : ℕ → α ↪ α) (T : Finset α) : ℕ → Finset α
  | 0 => T
  | n + 1 => (copyNode f T n).map (f n)

/-- The cumomer node of copy `T` at pool `i`: the pool paired with its transported label set.
The pairs keep pools distinct even when label sets coincide as bare position sets. -/
def copyVertex {α : Type*} (P : ℕ → Finset α) (f : ℕ → α ↪ α) (T : Finset α)
    (i : ℕ) : Finset α × Finset α :=
  (P i, copyNode f T i)

/-- The end-to-end carried fragment: the positions of `P 0` whose forward images stay inside
every step's transported domain `D i`. This is the largest fragment the reaction sequence
transports end to end, so its cardinality is the sequence's width. -/
def carriedFragment {α : Type*} [DecidableEq α] (P D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (l : ℕ) : Finset α :=
  (P 0).filter fun x => ∀ i < l, copyNode f {x} i ⊆ D i

/-- The weight-conserving edges of step `i` on weight level `k` for its transported fragment:
the `unimolecularEdges` of the domain `D i` along `f i`. From the carried fragment's
perspective each step is an injective transport, so this also gives the one-fragment
components of bimolecular `assemblyEdges` and `splittingEdges` when the step belongs to an
assembly or a splitting reaction. -/
def stepEdges {α : Type*} [DecidableEq α] (D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (i k : ℕ) : Finset (Finset α × Finset α) :=
  WantedExt.Biology.CumomerCascadeEdgeCountsWanted.unimolecularEdges (D i) (f i) k

/-- The isomorphic copies of the reaction path on weight level `k`, indexed by their initial
label sets: the `k`-element subsets of `P 0` that extend to a full chain of weight-`k`
cumomer nodes linked by each step's weight-conserving edges. -/
def chainStarters {α : Type*} [DecidableEq α] (P D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (l k : ℕ) : Finset (Finset α) :=
  ((P 0).powersetCard k).filter fun T =>
    (∀ i < l + 1, copyNode f T i ∈ (P i).powersetCard k) ∧
    (∀ i < l, (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i k)

/-- All isomorphic copies across positive weight levels, indexed by initial label set: the
nonempty subsets of `P 0` chaining at their own cardinality. Weight zero is excluded, as in
the translation that removes all-wildcard nodes. -/
def allChains {α : Type*} [DecidableEq α] (P D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (l : ℕ) : Finset (Finset α) :=
  (P 0).powerset.filter fun T =>
    T ≠ ∅ ∧
    (∀ i < l + 1, copyNode f T i ∈ (P i).powersetCard T.card) ∧
    (∀ i < l, (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i T.card)

/-- Transporting a label set forward to any pool preserves its cardinality, since every
step maps labels forward along an injective atom map. -/
private theorem card_copyNode {α : Type*} (f : ℕ → α ↪ α) (T : Finset α) (i : ℕ) :
    (copyNode f T i).card = T.card := by
  induction i with
  | zero => rfl
  | succ n ih =>
    have h : copyNode f T (n + 1) = (copyNode f T n).map (f n) := rfl
    rw [h, Finset.card_map, ih]

/-- Transporting forward to any pool is monotone in the initial label set. -/
private theorem copyNode_mono {α : Type*} (f : ℕ → α ↪ α) {S T : Finset α} (h : S ⊆ T)
    (i : ℕ) : copyNode f S i ⊆ copyNode f T i := by
  induction i with
  | zero => exact h
  | succ n ih => exact Finset.map_subset_map.mpr ih

/-- Every label transported to a pool comes from some initial label, transported there
as a singleton. -/
private theorem mem_copyNode_of_mem {α : Type*} (f : ℕ → α ↪ α) (T : Finset α) :
    ∀ (i : ℕ) (y : α), y ∈ copyNode f T i → ∃ x ∈ T, y ∈ copyNode f {x} i := by
  intro i
  induction i with
  | zero =>
    intro y hy
    exact ⟨y, hy, Finset.mem_singleton.mpr rfl⟩
  | succ n ih =>
    intro y hy
    have hmap : y ∈ (copyNode f T n).map (f n) := hy
    obtain ⟨z, hz, hfz⟩ := Finset.mem_map.mp hmap
    obtain ⟨x, hxT, hzx⟩ := ih z hz
    subst hfz
    exact ⟨x, hxT, Finset.mem_map.mpr ⟨z, hzx, rfl⟩⟩

/-- Transporting forward to any pool is injective in the initial label set. -/
private theorem copyNode_injective {α : Type*} (f : ℕ → α ↪ α) (i : ℕ) :
    Function.Injective (fun T => copyNode f T i) := by
  induction i with
  | zero =>
    intro S T h
    exact h
  | succ n ih =>
    intro S T h
    have h' : (copyNode f S n).map (f n) = (copyNode f T n).map (f n) := h
    exact ih (Finset.map_injective (f n) h')

/-- The carried fragment lies in the first pool. -/
private theorem carried_subset {α : Type*} [DecidableEq α] {P D : ℕ → Finset α}
    {f : ℕ → α ↪ α} {l : ℕ} {S : Finset α} (hS : S = carriedFragment P D f l) :
    S ⊆ P 0 := by
  intro x hx
  rw [hS] at hx
  simp only [carriedFragment, Finset.mem_filter] at hx
  exact hx.1

/-- Label sets inside the carried fragment transport into every step's transported
domain. -/
private theorem node_subset_domain {α : Type*} [DecidableEq α] {P D : ℕ → Finset α}
    {f : ℕ → α ↪ α} {l : ℕ} {S : Finset α} (hS : S = carriedFragment P D f l)
    {T : Finset α} (hTS : T ⊆ S) (i : ℕ) (hi : i < l) :
    copyNode f T i ⊆ D i := by
  intro y hy
  obtain ⟨x, hxT, hxy⟩ := mem_copyNode_of_mem f T i y hy
  have hxS : x ∈ S := hTS hxT
  rw [hS] at hxS
  simp only [carriedFragment, Finset.mem_filter] at hxS
  exact hxS.2 i hi hxy

/-- Label sets inside the carried fragment transport into every pool: into interior
pools through their transported domains, and into the last pool through the last
step's atom map. -/
private theorem node_subset_pool {α : Type*} [DecidableEq α] {P D : ℕ → Finset α}
    {f : ℕ → α ↪ α} {l : ℕ} {S : Finset α} (hl : 0 < l)
    (hD : ∀ i < l, D i ⊆ P i) (hmaps : ∀ i < l, (D i).map (f i) ⊆ P (i + 1))
    (hS : S = carriedFragment P D f l) {T : Finset α} (hTS : T ⊆ S) (i : ℕ)
    (hi : i ≤ l) : copyNode f T i ⊆ P i := by
  by_cases h : i < l
  · exact (node_subset_domain hS hTS i h).trans (hD i h)
  · have hil : i = l := by omega
    subst hil
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hl)
    have hsub : copyNode f T m ⊆ D m :=
      node_subset_domain hS hTS m (by omega)
    have hstep : copyNode f T (m + 1) = (copyNode f T m).map (f m) := rfl
    rw [hstep]
    exact (Finset.map_subset_map.mpr hsub).trans (hmaps m (by omega))

/-- A pair is a weight-conserving edge of a step exactly when its first component is a
`k`-element subset of the step's transported domain and its second component is the
forward image of the first. -/
private theorem mem_stepEdges {α : Type*} [DecidableEq α] (D : ℕ → Finset α)
    (f : ℕ → α ↪ α) (i k : ℕ) (U V : Finset α) :
    (U, V) ∈ stepEdges D f i k ↔ U ∈ (D i).powersetCard k ∧ V = U.map (f i) := by
  simp only [stepEdges,
    WantedExt.Biology.CumomerCascadeEdgeCountsWanted.unimolecularEdges,
    Finset.mem_image]
  constructor
  · rintro ⟨W, hWmem, hWeq⟩
    rw [Prod.mk.injEq] at hWeq
    obtain ⟨rfl, hmap⟩ := hWeq
    exact ⟨hWmem, hmap.symm⟩
  · rintro ⟨hU, rfl⟩
    exact ⟨U, hU, rfl⟩

/-- On each positive weight level `k` of the cumomer cascade, a reaction sequence of width `s`
through pairwise distinct pools induces `s.choose k` pairwise node-disjoint directed paths
isomorphic to the original reaction path, `2 ^ s - 1` in total, and no isomorphic copy on
levels above `s`. The same holds, with closed copies, when the last pool equals the first,
the other pools are distinct and every transported position returns to its own place.

Here pools are finite position sets, each step carries a transported domain by an injective
atom map into the next pool (so pools may shrink or grow through splitting and assembly
fragments), width is the cardinality of the end-to-end carried fragment, and an isomorphic
copy on level `k` is a chain of weight-`k` cumomer nodes linked by the steps'
weight-conserving edges. Weight zero is excluded, as in the translation that removes
all-wildcard nodes. The distinct-pools hypothesis and the closed-copy clause correct the
source's Lemma 3, whose copies can otherwise share nodes.

Source: M. Weitzel, W. Wiechert, K. Nöh, "The topology of metabolic isotope labeling
networks", BMC Bioinformatics 8 (2007), 315, https://doi.org/10.1186/1471-2105-8-315,
Definitions 5-7, Lemma 3 and its appendix proof. -/
public theorem isomorphic_paths_on_weight_levels {α : Type*} [DecidableEq α]
    (l : ℕ) (P D : ℕ → Finset α) (f : ℕ → α ↪ α) (S : Finset α) (s : ℕ)
    (hl : 0 < l)
    (hD : ∀ i < l, D i ⊆ P i)
    (hmaps : ∀ i < l, (D i).map (f i) ⊆ P (i + 1))
    (hS : S = carriedFragment P D f l)
    (hs : S.card = s) :
    (∀ k, 0 < k → chainStarters P D f l k = S.powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i ≤ l,
      copyNode f T i ∈ (P i).powersetCard k) ∧
    (∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i < l,
      (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i k) ∧
    (∀ k, 0 < k → k ≤ s → (chainStarters P D f l k).card = s.choose k) ∧
    (allChains P D f l = S.powerset.erase ∅ ∧
      (allChains P D f l).card = 2 ^ s - 1) ∧
    (∀ k, s < k → chainStarters P D f l k = ∅) ∧
    ((∀ i j, i ≤ l → j ≤ l → i ≠ j → P i ≠ P j) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f l k, ∀ i j, i ≤ l → j ≤ l →
        copyVertex P f T i = copyVertex P f T j → i = j) ∧
      (∀ k, 0 < k → k ≤ s → ∀ T ∈ chainStarters P D f l k,
        ∀ U ∈ chainStarters P D f l k,
        T ≠ U → ∀ i j, i ≤ l → j ≤ l →
        copyVertex P f T i ≠ copyVertex P f U j)) ∧
    ((P l = P 0 ∧ (∀ i j, i < l → j < l → i ≠ j → P i ≠ P j) ∧
      (∀ x ∈ S, copyNode f {x} l = {x})) →
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f l k,
        copyVertex P f T l = copyVertex P f T 0) ∧
      (∀ k, 0 < k → ∀ T ∈ chainStarters P D f l k, ∀ i j, i < l → j < l →
        copyVertex P f T i = copyVertex P f T j → i = j) ∧
      (∀ k, 0 < k → k ≤ s → ∀ T ∈ chainStarters P D f l k,
        ∀ U ∈ chainStarters P D f l k,
        T ≠ U → ∀ i j, i < l → j < l →
        copyVertex P f T i ≠ copyVertex P f U j))
    := by
  have hnodes : ∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i ≤ l,
      copyNode f T i ∈ (P i).powersetCard k := by
    intro k hk T hT i hi
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · exact node_subset_pool hl hD hmaps hS hTS i hi
    · rw [card_copyNode, hTcard]
  have hedges : ∀ k, 0 < k → ∀ T ∈ S.powersetCard k, ∀ i < l,
      (copyNode f T i, copyNode f T (i + 1)) ∈ stepEdges D f i k := by
    intro k hk T hT i hi
    obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hT
    rw [mem_stepEdges]
    refine ⟨?_, rfl⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · exact node_subset_domain hS hTS i hi
    · rw [card_copyNode, hTcard]
  have hchain : ∀ k, 0 < k → chainStarters P D f l k = S.powersetCard k := by
    intro k hk
    ext T
    simp only [chainStarters, Finset.mem_filter]
    constructor
    · rintro ⟨hTmem, _, hedges'⟩
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTmem
      refine Finset.mem_powersetCard.mpr ⟨?_, hTcard⟩
      intro x hxT
      have hxP : x ∈ P 0 := hTsub hxT
      have hxcar : ∀ i < l, copyNode f {x} i ⊆ D i := by
        intro i hi
        have hedge := hedges' i hi
        rw [mem_stepEdges] at hedge
        have hsub : copyNode f T i ⊆ D i :=
          (Finset.mem_powersetCard.mp hedge.1).1
        exact (copyNode_mono f (Finset.singleton_subset_iff.mpr hxT) i).trans hsub
      rw [hS]
      simp only [carriedFragment, Finset.mem_filter]
      exact ⟨hxP, hxcar⟩
    · intro hTmem
      obtain ⟨hTS, hTcard⟩ := Finset.mem_powersetCard.mp hTmem
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_, hTcard⟩, ?_, ?_⟩
      · exact hTS.trans (carried_subset hS)
      · intro i hi
        exact hnodes k hk T hTmem i (by omega)
      · intro i hi
        exact hedges k hk T hTmem i hi
  refine ⟨hchain, hnodes, hedges, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk0 _hks
    rw [hchain k hk0, Finset.card_powersetCard, hs]
  · have hall : allChains P D f l = S.powerset.erase ∅ := by
      ext T
      simp only [allChains, Finset.mem_filter, Finset.mem_powerset, Finset.mem_erase]
      constructor
      · rintro ⟨hTsub, hne, hnodes', hedges'⟩
        have hcard0 : T.card ≠ 0 := by
          intro h0
          exact hne (Finset.card_eq_zero.mp h0)
        have hkpos : 0 < T.card := Nat.pos_of_ne_zero hcard0
        have hTmem : T ∈ S.powersetCard T.card := by
          rw [← hchain T.card hkpos]
          simp only [chainStarters, Finset.mem_filter]
          exact ⟨Finset.mem_powersetCard.mpr ⟨hTsub, rfl⟩, hnodes', hedges'⟩
        exact ⟨hne, (Finset.mem_powersetCard.mp hTmem).1⟩
      · rintro ⟨hne, hTS⟩
        have hcard0 : T.card ≠ 0 := by
          intro h0
          exact hne (Finset.card_eq_zero.mp h0)
        have hkpos : 0 < T.card := Nat.pos_of_ne_zero hcard0
        have hTmem : T ∈ S.powersetCard T.card :=
          Finset.mem_powersetCard.mpr ⟨hTS, rfl⟩
        refine ⟨hTS.trans (carried_subset hS), hne, ?_, ?_⟩
        · intro i hi
          exact hnodes T.card hkpos T hTmem i (by omega)
        · intro i hi
          exact hedges T.card hkpos T hTmem i hi
    refine ⟨hall, ?_⟩
    have hmem : (∅ : Finset α) ∈ S.powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset S)
    rw [hall, Finset.card_erase_of_mem hmem, Finset.card_powerset, hs]
  · intro k hsk
    have hk0 : 0 < k := by omega
    rw [hchain k hk0, Finset.powersetCard_eq_empty]
    omega
  · intro hdist
    constructor
    · intro k _hk T _hT i j hi hj hvern
      have hP : P i = P j := congrArg Prod.fst hvern
      by_contra hne
      exact hdist i j hi hj hne hP
    · intro k _hk _hks T _hT U _hU hTU i j hi hj hcontra
      have hP : P i = P j := congrArg Prod.fst hcontra
      have hij : i = j := by
        by_contra hne
        exact hdist i j hi hj hne hP
      have hN : copyNode f T i = copyNode f U i := by
        have h2 : copyNode f T i = copyNode f U j := congrArg Prod.snd hcontra
        rwa [← hij] at h2
      exact hTU (copyNode_injective f i hN)
  · rintro ⟨hPl, hdist', hclosed⟩
    constructor
    · intro k hk T hT
      rw [hchain k hk] at hT
      have hTS : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      have hNl : copyNode f T l = T := by
        ext y
        constructor
        · intro hy
          obtain ⟨x, hxT, hxy⟩ := mem_copyNode_of_mem f T l y hy
          have hxx : copyNode f {x} l = {x} := hclosed x (hTS hxT)
          rw [hxx, Finset.mem_singleton] at hxy
          rw [hxy]
          exact hxT
        · intro hy
          have hmem : y ∈ copyNode f {y} l := by
            rw [hclosed y (hTS hy)]
            exact Finset.mem_singleton.mpr rfl
          exact copyNode_mono f (Finset.singleton_subset_iff.mpr hy) l hmem
      have hN0 : copyNode f T 0 = T := rfl
      simp only [copyVertex, hPl, hNl, hN0]
    · constructor
      · intro k _hk T _hT i j hi hj hvern
        have hP : P i = P j := congrArg Prod.fst hvern
        by_contra hne
        exact hdist' i j hi hj hne hP
      · intro k _hk _hks T _hT U _hU hTU i j hi hj hcontra
        have hP : P i = P j := congrArg Prod.fst hcontra
        have hij : i = j := by
          by_contra hne
          exact hdist' i j hi hj hne hP
        have hN : copyNode f T i = copyNode f U i := by
          have h2 : copyNode f T i = copyNode f U j := congrArg Prod.snd hcontra
          rwa [← hij] at h2
        exact hTU (copyNode_injective f i hN)

end WantedExt.Biology.CumomerCascadeIsomorphicPathsWanted
