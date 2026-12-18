/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Greedy completion of a partial colouring with repeated colours

A partial proper colouring `φ : V → Option (Fin k)` of a finite graph can be completed greedily
to a proper colouring with the same `k` colours as soon as every uncoloured vertex `v` sees few
colours: when `v` is coloured, the forbidden colours are those on its neighbours, and every
colour that `φ` already repeats on the neighbourhood of `v` saves one colour. This is the last
step of the naive colouring procedure of M. Molloy and B. Reed, *Graph Colouring and the
Probabilistic Method*, Springer, 2002, Chapter 10 (not read; unverified).

## Main definitions

* `IsPartialColoring G φ`: adjacent vertices never receive the same colour under `φ`.
* `coloredNbrs G φ v`: the neighbours of `v` that `φ` colours.
* `nbrColors G φ v`: the colours that `φ` uses on the neighbours of `v`.
* `repeatedColors G φ v`: the colours that `φ` uses on at least two neighbours of `v`.

## Main results

* `colorable_of_partialColoring`: if `deg v + |nbrColors v| < k + |coloredNbrs v|` for every
  uncoloured `v`, then `G` is `k`-colourable.
* `colorable_of_repeatedColors`: if `deg v < k + |repeatedColors v|` for every uncoloured `v`,
  then `G` is `k`-colourable.
-/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.SimpleGraph.LocallySparse

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {k : ℕ}

-- **Partial proper colouring.** Let $G$ be a finite simple graph on $V$ and $k \in \mathbb{N}$.
-- A partial colouring of $G$ with $k$ colours is a map $\varphi$ that assigns to each vertex $v$
-- either a colour $\varphi(v) \in \{0, \dots, k - 1\}$ or nothing, in which case $v$ is
-- uncoloured. It is proper when no two adjacent vertices receive the same colour; uncoloured
-- vertices impose no constraint.
def IsPartialColoring (φ : V → Option (Fin k)) : Prop :=
  ∀ u v, G.Adj u v → ∀ c, φ u = some c → φ v ≠ some c

-- **Coloured neighbours.** For a partial colouring $\varphi$ of a finite simple graph $G$ with
-- $k$ colours and a vertex $v$, the set of neighbours of $v$ that $\varphi$ colours.
def coloredNbrs (φ : V → Option (Fin k)) (v : V) : Finset V :=
  (G.neighborFinset v).filter fun u => (φ u).isSome

-- **Colours on a neighbourhood.** For a partial colouring $\varphi$ of a finite simple graph
-- $G$ with $k$ colours and a vertex $v$, the set of colours $c$ with $\varphi(u) = c$ for some
-- neighbour $u$ of $v$.
def nbrColors (φ : V → Option (Fin k)) (v : V) : Finset (Fin k) :=
  (G.neighborFinset v).biUnion fun u => (φ u).toFinset

-- **Repeated colours on a neighbourhood.** For a partial colouring $\varphi$ of a finite
-- simple graph $G$ with $k$ colours and a vertex $v$, the set of colours
-- $c \in \{0, \dots, k - 1\}$ with $\varphi(u) = c$ for at least two neighbours $u$ of $v$.
def repeatedColors (φ : V → Option (Fin k)) (v : V) : Finset (Fin k) :=
  univ.filter fun c => 2 ≤ ((G.neighborFinset v).filter fun u => φ u = some c).card

variable {G}

theorem mem_nbrColors {φ : V → Option (Fin k)} {v : V} {c : Fin k} :
    c ∈ nbrColors G φ v ↔ ∃ u, G.Adj v u ∧ φ u = some c := by
  simp [nbrColors, Option.mem_toFinset]

theorem coloredNbrs_subset (φ : V → Option (Fin k)) (v : V) :
    coloredNbrs G φ v ⊆ G.neighborFinset v :=
  filter_subset _ _

-- The coloured neighbours of `v` are partitioned by their colours: their number is at least
-- the number of colours used plus the number of colours used twice.
private theorem card_repeatedColors_add_card_nbrColors_le (φ : V → Option (Fin k)) (v : V) :
    (repeatedColors G φ v).card + (nbrColors G φ v).card ≤ (coloredNbrs G φ v).card := by
  classical
  set F : Fin k → Finset V := fun c => (G.neighborFinset v).filter fun u => φ u = some c
  have hcol : coloredNbrs G φ v = (nbrColors G φ v).biUnion F := by
    ext u
    simp only [coloredNbrs, mem_filter, mem_biUnion, mem_nbrColors, F,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hu, hs⟩
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨c, ⟨u, hu, hc⟩, hu, hc⟩
    · rintro ⟨c, -, hu, hc⟩
      exact ⟨hu, by simp [hc]⟩
  have hdisj : (nbrColors G φ v : Set (Fin k)).PairwiseDisjoint F := by
    intro c _ d _ hcd
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [F, mem_filter] at hu hu'
    exact hcd (Option.some_injective _ (hu.2.symm.trans hu'.2))
  rw [hcol, card_biUnion hdisj]
  have hrep : repeatedColors G φ v = (nbrColors G φ v).filter fun c => 2 ≤ (F c).card := by
    ext c
    simp only [repeatedColors, mem_filter, mem_univ, true_and, mem_nbrColors, F]
    constructor
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le two_pos h)
      simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hu
      exact ⟨u, hu⟩
    · exact fun h => h.2
  rw [hrep, card_filter, card_eq_sum_ones (nbrColors G φ v), ← sum_add_distrib]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨u, hu, hcu⟩ := mem_nbrColors.mp hc
  have h1 : 1 ≤ (F c).card :=
    Finset.card_pos.mpr ⟨u, by simp [F, hu, hcu]⟩
  split_ifs with h2 <;> omega

/-- Recolouring one uncoloured vertex `v` adds at most one colour to the neighbourhood of `w`
and exactly as many coloured neighbours. -/
private theorem update_count_le [DecidableEq V] {φ : V → Option (Fin k)} {v : V}
    (hv : φ v = none) (c : Fin k) (w : V) :
    (nbrColors G (Function.update φ v (some c)) w).card + (coloredNbrs G φ w).card ≤
      (nbrColors G φ w).card + (coloredNbrs G (Function.update φ v (some c)) w).card := by
  by_cases hvw : G.Adj w v
  · have h1 : nbrColors G (Function.update φ v (some c)) w ⊆ insert c (nbrColors G φ w) := by
      intro d hd
      obtain ⟨u, hu, hdu⟩ := mem_nbrColors.mp hd
      by_cases huv : u = v
      · subst huv
        simp only [Function.update_self, Option.some.injEq] at hdu
        simp [hdu]
      · rw [Function.update_of_ne huv] at hdu
        exact mem_insert_of_mem (mem_nbrColors.mpr ⟨u, hu, hdu⟩)
    have h2 : coloredNbrs G (Function.update φ v (some c)) w =
        insert v (coloredNbrs G φ w) := by
      ext u
      by_cases huv : u = v
      · subst huv
        simp [coloredNbrs, hvw]
      · simp [coloredNbrs, huv]
    have h3 : v ∉ coloredNbrs G φ w := by simp [coloredNbrs, hv]
    rw [h2, card_insert_of_notMem h3]
    have := (card_le_card h1).trans (card_insert_le _ _)
    omega
  · have hn : ∀ u ∈ G.neighborFinset w, Function.update φ v (some c) u = φ u := by
      intro u hu
      have huv : u ≠ v := by
        rintro rfl
        exact hvw (by simpa using hu)
      exact Function.update_of_ne huv _ _
    have h1 : nbrColors G (Function.update φ v (some c)) w = nbrColors G φ w :=
      biUnion_congr rfl fun u hu => by rw [hn u hu]
    have h2 : coloredNbrs G (Function.update φ v (some c)) w = coloredNbrs G φ w :=
      filter_congr fun u hu => by rw [hn u hu]
    rw [h1, h2, add_comm]

/-- **Greedy completion of a partial colouring.** Let $G$ be a finite simple graph,
$k \in \mathbb{N}$, and $\varphi$ a partial proper colouring of $G$ with $k$ colours. For a
vertex $v$ write $d(v)$ for its degree, $C(v)$ for the set of neighbours of $v$ that $\varphi$
colours, and $\varphi(C(v))$ for the set of colours that $\varphi$ uses on $C(v)$. If every
uncoloured vertex $v$ satisfies
$$d(v) + |\varphi(C(v))| < k + |C(v)|,$$
then $G$ has a proper colouring with $k$ colours.

Source: [M. Molloy and B. Reed, *Graph Colouring and the Probabilistic Method* (Chapter 10, the
final greedy step)][molloy2002graph] (not read; unverified). -/
theorem colorable_of_partialColoring (φ : V → Option (Fin k)) (hφ : IsPartialColoring G φ)
    (hsave : ∀ v, φ v = none →
      G.degree v + (nbrColors G φ v).card < k + (coloredNbrs G φ v).card) :
    G.Colorable k := by
  classical
  induction hn : (univ.filter fun v => φ v = none).card using Nat.strong_induction_on
    generalizing φ with
  | _ n ih =>
    by_cases hnone : ∃ v, φ v = none
    · obtain ⟨v, hv⟩ := hnone
      have hlt : (nbrColors G φ v).card < k := by
        have h1 := hsave v hv
        have h2 := card_le_card (coloredNbrs_subset (G := G) φ v)
        rw [G.card_neighborFinset_eq_degree] at h2
        omega
      obtain ⟨c, hc⟩ : ∃ c, c ∉ nbrColors G φ v := by
        by_contra hall
        simp only [not_exists, not_not] at hall
        have : (univ : Finset (Fin k)) ⊆ nbrColors G φ v := fun c _ => hall c
        have := card_le_card this
        simp at this
        omega
      set φ' := Function.update φ v (some c) with hφ'
      have hφ'p : IsPartialColoring G φ' := by
        intro x y hxy d hx hy
        by_cases hxv : x = v
        · subst hxv
          have hyv : y ≠ x := (G.ne_of_adj hxy).symm
          rw [hφ', Function.update_self] at hx
          rw [hφ', Function.update_of_ne hyv] at hy
          exact hc (mem_nbrColors.mpr ⟨y, hxy, by rw [hy, ← hx]⟩)
        · rw [hφ', Function.update_of_ne hxv] at hx
          by_cases hyv : y = v
          · subst hyv
            rw [hφ', Function.update_self] at hy
            exact hc (mem_nbrColors.mpr ⟨x, hxy.symm, by rw [hx, ← hy]⟩)
          · rw [hφ', Function.update_of_ne hyv] at hy
            exact hφ x y hxy d hx hy
      have hset : (univ.filter fun w => φ' w = none) =
          (univ.filter fun w => φ w = none).erase v := by
        ext w
        by_cases hwv : w = v
        · subst hwv
          simp [hφ']
        · simp [hφ', hwv]
      have hmem : v ∈ univ.filter fun w => φ w = none := by simp [hv]
      refine ih _ ?_ φ' hφ'p ?_ rfl
      · rw [hset, card_erase_of_mem hmem, ← hn]
        exact Nat.sub_lt (card_pos.mpr ⟨v, hmem⟩) one_pos
      · intro w hw
        have hwv : w ≠ v := by
          rintro rfl
          simp [hφ'] at hw
        rw [hφ', Function.update_of_ne hwv] at hw
        have h1 : (nbrColors G φ' w).card + (coloredNbrs G φ w).card ≤
            (nbrColors G φ w).card + (coloredNbrs G φ' w).card := update_count_le hv c w
        have h2 := hsave w hw
        omega
    · simp only [not_exists] at hnone
      refine ⟨SimpleGraph.Coloring.mk (fun v => (φ v).get (Option.ne_none_iff_isSome.mp
        (hnone v))) ?_⟩
      intro u w huw heq
      exact hφ u w huw _ (Option.eq_some_of_isSome _) (by
        rw [Option.eq_some_of_isSome (Option.ne_none_iff_isSome.mp (hnone w))]
        exact congrArg some heq.symm)

/-- **Greedy completion from repeated colours.** Let $G$ be a finite simple graph,
$k \in \mathbb{N}$, and $\varphi$ a partial proper colouring of $G$ with $k$ colours. For a
vertex $v$ write $d(v)$ for its degree and $r(v)$ for the number of colours that $\varphi$ uses
on at least two neighbours of $v$. If every uncoloured vertex $v$ satisfies $d(v) < k + r(v)$,
then $G$ has a proper colouring with $k$ colours.

Source: [M. Molloy and B. Reed, *Graph Colouring and the Probabilistic Method* (Chapter
10)][molloy2002graph] (not read; unverified). -/
theorem colorable_of_repeatedColors (φ : V → Option (Fin k)) (hφ : IsPartialColoring G φ)
    (hsave : ∀ v, φ v = none → G.degree v < k + (repeatedColors G φ v).card) :
    G.Colorable k := by
  refine colorable_of_partialColoring φ hφ fun v hv => ?_
  have := card_repeatedColors_add_card_nbrColors_le (G := G) φ v
  have := hsave v hv
  omega

end MathlibExt.Combinatorics.SimpleGraph.LocallySparse
