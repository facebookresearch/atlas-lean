/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import MathlibExt.Combinatorics.JaccardLattice
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.List.Nodup

/-!
# Colinear matchings and the ordered Jaccard index

A colinear matching between two lists `u` and `v` is a set of index pairs `(i, j)` with
`u[i] = v[j]` in which no two pairs cross: `i < i'` exactly when `j < j'`. Išerić, Alkan, Hach
and Numanagić (2022) replace the size of the intersection of the entry sets in the Jaccard index
by the largest size `colinearMatchSize u v` of a colinear matching, which gives the ordered
Jaccard index `orderedJaccard u v`. Applied to the lists of `k`-mers of two strings, these are
their maximum colinear `k`-mer matching and their ordered `k`-mer Jaccard index.

## Main results

* `card_le_colinearMatchSize`, `exists_isColinearMatching_card_eq`: `colinearMatchSize u v` is
  the largest cardinality of a colinear matching between `u` and `v`.
* `colinearMatchSize_le_card_inter`, `orderedJaccard_le_jaccardIndex`: when `u` has no repeated
  entry, `colinearMatchSize u v ≤ |u.toFinset ∩ v.toFinset|`, so the ordered Jaccard index is at
  most the Jaccard index of the entry sets.
* `colinearMatchSize_eq_card_inter`, `orderedJaccard_eq_jaccardIndex`: when `u` has no repeated
  entry and the set `matchPairs u v` of all index pairs of equal entries is colinear, equality
  holds in both.
* `scan_eq_colinearMatchSize`, `scanSteps_le`: when neither `u` nor `v` has a repeated entry and
  `matchPairs u v` is colinear, the two-pointer scan `scan` through `u` and `v` together returns
  `colinearMatchSize u v`; on any two lists it takes at most `u.length + v.length` steps.
* `jaccardIndex_eq_one_sub_jaccardDist`: the Jaccard index of finite sets is one minus the
  lattice Jaccard distance `JaccardLattice.jaccardDist` of the cardinality valuation.

## References

* H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
  duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022),
  article 4, doi:10.1186/s13015-022-00210-2, Methods, section "Putative SD detection".
-/

@[expose] public section

namespace MetaMathlibExt.OrderedJaccard

variable {β : Type*} [DecidableEq β]

/-- **Index pairs of equal entries.** For lists `u` and `v`, `matchPairs u v` is the finite set
of index pairs `(i, j)` with `i < u.length`, `j < v.length` and `u[i] = v[j]`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (index pairs of equal `k`-mers). -/
def matchPairs (u v : List β) : Finset (ℕ × ℕ) :=
  (Finset.range u.length ×ˢ Finset.range v.length).filter fun p => u[p.1]? = v[p.2]?

/-- **Colinear set of index pairs.** A finite set `M` of index pairs is colinear when no two of
its pairs cross: `p.1 < q.1 ↔ p.2 < q.2` for all `p ∈ M` and `q ∈ M`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (colinear pairs of a `k`-mer matching). -/
abbrev IsColinear (M : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, p.1 < q.1 ↔ p.2 < q.2

/-- **Colinear matching.** A colinear matching between lists `u` and `v` is a colinear set `M`
of index pairs of equal entries: `M ⊆ matchPairs u v` and `IsColinear M`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (colinear `k`-mer matching). -/
abbrev IsColinearMatching (u v : List β) (M : Finset (ℕ × ℕ)) : Prop :=
  M ⊆ matchPairs u v ∧ IsColinear M

/-- **Size of a maximum colinear matching.** `colinearMatchSize u v` is the maximum of `M.card`
over the colinear subsets `M` of `matchPairs u v`; the source writes it `u ⊛ v`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (the operation `⊛`). -/
def colinearMatchSize (u v : List β) : ℕ :=
  ((matchPairs u v).powerset.filter IsColinear).sup Finset.card

/-- **Jaccard index of finite sets.** For finite sets `A` and `B`,
`jaccardIndex A B = |A ∩ B| / |A ∪ B|` as a real number. Lean's division by zero gives
`jaccardIndex ∅ ∅ = 0`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (Jaccard index `J`). -/
noncomputable def jaccardIndex (A B : Finset β) : ℝ :=
  ((A ∩ B).card : ℝ) / (A ∪ B).card

/-- **Ordered Jaccard index of two lists.** For lists `u` and `v`,
`orderedJaccard u v = colinearMatchSize u v / |u.toFinset ∪ v.toFinset|` as a real number.
Lean's division by zero gives `orderedJaccard [] [] = 0`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (ordered Jaccard index `Ĵ`). -/
noncomputable def orderedJaccard (u v : List β) : ℝ :=
  (colinearMatchSize u v : ℝ) / (u.toFinset ∪ v.toFinset).card

/-- **Two-pointer scan for shared entries.** `scan u v` walks through `u` and `v` together and
counts matches. It is `0` when `u` or `v` is empty. At heads `x` of `u` and `y` of `v`, it counts
a match and drops both heads when `x = y`; otherwise it drops `y` when `x` occurs in the rest of
`v`, and drops `x` when it does not.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (a simple scan through `s` and `s'` at the same time,
after Lemma 1). -/
def scan : List β → List β → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: u, y :: v =>
    if x = y then scan u v + 1 else if x ∈ v then scan (x :: u) v else scan u (y :: v)
termination_by u v => u.length + v.length

/-- **Steps of the two-pointer scan.** `scanSteps u v` counts the steps of `scan u v`: it is `0`
when `u` or `v` is empty, and at heads `x` of `u` and `y` of `v` it is one more than the count
for the pair of lists that `scan` continues with.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (linear time of the scan, after Lemma 1). -/
def scanSteps : List β → List β → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: u, y :: v =>
    (if x = y then scanSteps u v else if x ∈ v then scanSteps (x :: u) v
      else scanSteps u (y :: v)) + 1
termination_by u v => u.length + v.length

/-- **Membership in the index pairs of equal entries.** For lists `u`, `v` and a pair `p` of
natural numbers, `p ∈ matchPairs u v` if and only if `p.1 < u.length`, `p.2 < v.length` and
`u[p.1] = v[p.2]`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection". -/
theorem mem_matchPairs {u v : List β} {p : ℕ × ℕ} :
    p ∈ matchPairs u v ↔ ∃ (h₁ : p.1 < u.length) (h₂ : p.2 < v.length), u[p.1] = v[p.2] := by
  simp only [matchPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, Option.some_inj] at h
    exact ⟨h₁, h₂, h⟩
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨⟨h₁, h₂⟩, ?_⟩
    rw [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂, h]

/-- **Every colinear matching is at most a maximum one.** For lists `u` and `v` and a colinear
matching `M` between them, `M.card ≤ colinearMatchSize u v`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (the operation `⊛`). -/
theorem card_le_colinearMatchSize {u v : List β} {M : Finset (ℕ × ℕ)}
    (h : IsColinearMatching u v M) : M.card ≤ colinearMatchSize u v :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h.1, h.2⟩)

/-- **A maximum colinear matching exists.** For lists `u` and `v` there is a colinear matching
`M` between them with `M.card = colinearMatchSize u v`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (the operation `⊛`). -/
theorem exists_isColinearMatching_card_eq (u v : List β) :
    ∃ M, IsColinearMatching u v M ∧ M.card = colinearMatchSize u v := by
  obtain ⟨M, hM, h⟩ := Finset.exists_mem_eq_sup ((matchPairs u v).powerset.filter IsColinear)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩ Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact ⟨M, hM, h.symm⟩

private theorem eq_of_fst_eq {M : Finset (ℕ × ℕ)} (hM : IsColinear M) {p q : ℕ × ℕ}
    (hp : p ∈ M) (hq : q ∈ M) (h : p.1 = q.1) : p = q := by
  have h₁ := hM p hp q hq
  have h₂ := hM q hq p hp
  have a : ¬ p.2 < q.2 := fun hlt => by have := h₁.2 hlt; omega
  have b : ¬ q.2 < p.2 := fun hlt => by have := h₂.2 hlt; omega
  exact Prod.ext h (by omega)

/-- **A colinear matching is at most the number of shared entries.** For lists `u` and `v` such
that `u` has no repeated entry, `colinearMatchSize u v ≤ |u.toFinset ∩ v.toFinset|`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", proof of Lemma 1 (first inequality). -/
theorem colinearMatchSize_le_card_inter {u : List β} (hu : u.Nodup) (v : List β) :
    colinearMatchSize u v ≤ (u.toFinset ∩ v.toFinset).card := by
  obtain ⟨M, ⟨hsub, hcol⟩, hcard⟩ := exists_isColinearMatching_card_eq u v
  rw [← hcard, ← Finset.card_image_of_injective (u.toFinset ∩ v.toFinset)
    (Option.some_injective β)]
  refine Finset.card_le_card_of_injOn (fun p => u[p.1]?) ?_ ?_
  · intro p hp
    obtain ⟨h₁, h₂, h⟩ := mem_matchPairs.1 (hsub hp)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨u[p.1], ?_, (List.getElem?_eq_getElem h₁).symm⟩)
    refine Finset.mem_inter.2 ⟨List.mem_toFinset.2 (List.getElem_mem _), ?_⟩
    rw [h]
    exact List.mem_toFinset.2 (List.getElem_mem _)
  · intro p hp q hq hpq
    obtain ⟨hp₁, -, -⟩ := mem_matchPairs.1 (hsub hp)
    obtain ⟨hq₁, -, -⟩ := mem_matchPairs.1 (hsub hq)
    simp only [List.getElem?_eq_getElem hp₁, List.getElem?_eq_getElem hq₁, Option.some_inj] at hpq
    exact eq_of_fst_eq hcol hp hq ((hu.getElem_inj_iff).1 hpq)

private theorem card_inter_le_card_matchPairs (u v : List β) :
    (u.toFinset ∩ v.toFinset).card ≤ (matchPairs u v).card := by
  refine Finset.card_le_card_of_injOn (fun x => (u.idxOf x, v.idxOf x)) ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hx
    rw [Finset.mem_coe, mem_matchPairs]
    exact ⟨List.idxOf_lt_length_of_mem hx.1, List.idxOf_lt_length_of_mem hx.2, by simp⟩
  · intro x hx y _ hxy
    rw [Finset.mem_coe, Finset.mem_inter, List.mem_toFinset, List.mem_toFinset] at hx
    exact (List.idxOf_inj hx.1).1 (congrArg Prod.fst hxy)

/-- **Ordered and unordered intersections agree without crossings.** For lists `u` and `v` such
that `u` has no repeated entry and the set `matchPairs u v` of all index pairs of equal entries is
colinear, `colinearMatchSize u v = |u.toFinset ∩ v.toFinset|`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", proof of Lemma 1. -/
theorem colinearMatchSize_eq_card_inter {u : List β} (hu : u.Nodup) {v : List β}
    (hc : IsColinear (matchPairs u v)) :
    colinearMatchSize u v = (u.toFinset ∩ v.toFinset).card :=
  le_antisymm (colinearMatchSize_le_card_inter hu v)
    ((card_inter_le_card_matchPairs u v).trans (card_le_colinearMatchSize ⟨fun _ h => h, hc⟩))

/-- **The ordered Jaccard index is at most the Jaccard index.** For lists `u` and `v` such that
`u` has no repeated entry, `orderedJaccard u v ≤ jaccardIndex u.toFinset v.toFinset`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", proof of Lemma 1 (first inequality). -/
theorem orderedJaccard_le_jaccardIndex {u : List β} (hu : u.Nodup) (v : List β) :
    orderedJaccard u v ≤ jaccardIndex u.toFinset v.toFinset :=
  div_le_div_of_nonneg_right (by exact_mod_cast colinearMatchSize_le_card_inter hu v)
    (Nat.cast_nonneg _)

/-- **Ordered Jaccard index equals the Jaccard index without crossings.** For lists `u` and `v`
such that `u` has no repeated entry and the set `matchPairs u v` of all index pairs of equal
entries is colinear, `orderedJaccard u v = jaccardIndex u.toFinset v.toFinset`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection", Lemma 1 and its proof. -/
theorem orderedJaccard_eq_jaccardIndex {u : List β} (hu : u.Nodup) {v : List β}
    (hc : IsColinear (matchPairs u v)) :
    orderedJaccard u v = jaccardIndex u.toFinset v.toFinset := by
  rw [orderedJaccard, jaccardIndex, colinearMatchSize_eq_card_inter hu hc]

/-- **Jaccard index and lattice Jaccard distance.** For finite sets `A` and `B`, the Jaccard index
is one minus the lattice Jaccard distance of the cardinality valuation:
`jaccardIndex A B = 1 - JaccardLattice.jaccardDist (fun X => (X.card : ℝ)) A B`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (Jaccard index `J`). -/
theorem jaccardIndex_eq_one_sub_jaccardDist (A B : Finset β) :
    jaccardIndex A B = 1 - JaccardLattice.jaccardDist (fun X : Finset β => (X.card : ℝ)) A B := by
  simp [jaccardIndex, JaccardLattice.jaccardDist]

private def OrderConsistent (u v : List β) : Prop :=
  ∀ a ∈ u, ∀ b ∈ u, a ∈ v → b ∈ v → (u.idxOf a < u.idxOf b ↔ v.idxOf a < v.idxOf b)

private theorem orderConsistent_of_isColinear {u v : List β}
    (hc : IsColinear (matchPairs u v)) : OrderConsistent u v := by
  intro a ha b hb hav hbv
  have mem : ∀ x, x ∈ u → x ∈ v → (u.idxOf x, v.idxOf x) ∈ matchPairs u v := fun x hxu hxv =>
    mem_matchPairs.2 ⟨List.idxOf_lt_length_of_mem hxu, List.idxOf_lt_length_of_mem hxv, by simp⟩
  exact hc _ (mem a ha hav) _ (mem b hb hbv)

private theorem orderConsistent_of_cons_left {x : β} {u v : List β} (hx : x ∉ u)
    (h : OrderConsistent (x :: u) v) : OrderConsistent u v := by
  intro a ha b hb hav hbv
  have hxa : x ≠ a := fun e => hx (e ▸ ha)
  have hxb : x ≠ b := fun e => hx (e ▸ hb)
  have := h a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hav hbv
  rwa [List.idxOf_cons_ne u hxa, List.idxOf_cons_ne u hxb, Nat.succ_lt_succ_iff] at this

private theorem orderConsistent_of_cons_right {y : β} {u v : List β} (hy : y ∉ v)
    (h : OrderConsistent u (y :: v)) : OrderConsistent u v := by
  intro a ha b hb hav hbv
  have hya : y ≠ a := fun e => hy (e ▸ hav)
  have hyb : y ≠ b := fun e => hy (e ▸ hbv)
  have := h a ha b hb (List.mem_cons_of_mem y hav) (List.mem_cons_of_mem y hbv)
  rwa [List.idxOf_cons_ne v hya, List.idxOf_cons_ne v hyb, Nat.succ_lt_succ_iff] at this

private theorem scan_eq_card_inter_aux : ∀ u v : List β, u.Nodup → v.Nodup →
    OrderConsistent u v → scan u v = (u.toFinset ∩ v.toFinset).card
  | [], v, _, _, _ => by simp [scan]
  | x :: u, [], _, _, _ => by simp [scan]
  | x :: u, y :: v, hu, hv, ho => by
    have hu' := List.nodup_cons.1 hu
    have hv' := List.nodup_cons.1 hv
    rw [scan]
    split_ifs with hxy hxv
    · subst hxy
      rw [scan_eq_card_inter_aux u v hu'.2 hv'.2
        (orderConsistent_of_cons_right hv'.1 (orderConsistent_of_cons_left hu'.1 ho)),
        List.toFinset_cons, List.toFinset_cons, ← Finset.insert_inter_distrib,
        Finset.card_insert_of_notMem]
      rw [Finset.mem_inter, List.mem_toFinset]
      exact fun h => hu'.1 h.1
    · have hyu : y ∉ x :: u := by
        intro hy
        rcases List.mem_cons.1 hy with h | h
        · exact hxy h.symm
        have := ho x List.mem_cons_self y hy (List.mem_cons_of_mem y hxv) List.mem_cons_self
        rw [List.idxOf_cons_self, List.idxOf_cons_ne u hxy, List.idxOf_cons_self,
          List.idxOf_cons_ne v (Ne.symm hxy)] at this
        exact absurd (this.1 (Nat.succ_pos _)) (Nat.not_lt_zero _)
      rw [scan_eq_card_inter_aux (x :: u) v hu hv'.2 (orderConsistent_of_cons_right hv'.1 ho),
        List.toFinset_cons (a := y), Finset.inter_insert_of_notMem (List.mem_toFinset.not.2 hyu)]
    · have hxv' : x ∉ y :: v := by
        intro hx
        rcases List.mem_cons.1 hx with h | h
        · exact hxy h
        · exact hxv h
      rw [scan_eq_card_inter_aux u (y :: v) hu'.2 hv (orderConsistent_of_cons_left hu'.1 ho),
        List.toFinset_cons (a := x), Finset.insert_inter_of_notMem (List.mem_toFinset.not.2 hxv')]
termination_by u v => u.length + v.length

/-- **The two-pointer scan computes the maximum colinear matching.** For lists `u` and `v` such
that neither `u` nor `v` has a repeated entry and the set `matchPairs u v` of all index pairs of
equal entries is colinear, `scan u v = colinearMatchSize u v`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (computing `s ⊛ s'` by a simple scan, after Lemma 1). -/
theorem scan_eq_colinearMatchSize {u v : List β} (hu : u.Nodup) (hv : v.Nodup)
    (hc : IsColinear (matchPairs u v)) : scan u v = colinearMatchSize u v := by
  rw [scan_eq_card_inter_aux u v hu hv (orderConsistent_of_isColinear hc),
    colinearMatchSize_eq_card_inter hu hc]

/-- **The two-pointer scan takes linearly many steps.** For all lists `u` and `v`,
`scanSteps u v ≤ u.length + v.length`.

Source: H. Išerić, C. Alkan, F. Hach and I. Numanagić, *Fast characterization of segmental
duplication structure in multiple genome assemblies*, Algorithms Mol. Biol. 17 (2022), article
4, Methods, "Putative SD detection" (linear time of the scan, after Lemma 1). -/
theorem scanSteps_le : ∀ u v : List β, scanSteps u v ≤ u.length + v.length
  | [], _ => by simp [scanSteps]
  | _ :: _, [] => by simp [scanSteps]
  | x :: u, y :: v => by
    have h₁ := scanSteps_le u v
    have h₂ := scanSteps_le (x :: u) v
    have h₃ := scanSteps_le u (y :: v)
    rw [scanSteps]
    simp only [List.length_cons] at h₁ h₂ h₃ ⊢
    split_ifs <;> omega
termination_by u v => u.length + v.length

end MetaMathlibExt.OrderedJaccard
