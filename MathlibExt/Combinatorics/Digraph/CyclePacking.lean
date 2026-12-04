/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Length-constrained cycle packings in a directed graph

Source: D. J. Abraham, A. Blum and T. Sandholm, "Clearing algorithms for barter exchange
markets: enabling nationwide kidney exchanges", EC 2007, the opening graph model: one vertex per
agent, an arc `u → v` when `u` wants the item of `v`, and an exchange is a collection of
vertex-disjoint directed cycles, each of length at most a bound `L`.

This file treats a *partial* exchange. A set `S` of selected vertices is packed by a
successor permutation `σ` of `S` when every selected vertex has an arc of `G` to its successor
and lies on a cycle of `σ` whose length `Function.minimalPeriod σ v` is between `2` and `L`.
Requiring length at least `2` excludes fixed points, so a self-loop never counts as an exchange;
unselected vertices take part in no cycle. For a finite vertex type the objective is the
largest number of vertices that can be packed, computed by exhaustive maximization over all
vertex subsets.

## Main definitions

* `IsCyclePacking G L S σ`: `σ` packs `S` in `G` with cycle lengths in `[2, L]`.
* `IsPackable G L S`: some successor permutation packs `S`.
* `maxCovered G L`: the largest cardinality of a packable vertex set (finite vertex type).

## Main statements

* `IsCyclePacking.apply_ne`: a packing moves every selected vertex (no self-loops).
* `isPackable_iff_exists_perm`: equivalent one-permutation form, a permutation of all vertices
  fixing every unselected vertex, as used for perfect covers.
* `card_le_maxCovered`, `exists_isPackable_card_eq_maxCovered`, `isGreatest_maxCovered`,
  `maxCovered_eq_iff`: `maxCovered` is an upper bound on every packing and is attained.
* `IsPackable.mono`, `maxCovered_mono`: relaxing the length bound can only help.
* `maxCovered_eq_zero_of_le_one`: with bound at most `1` nothing can be packed.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.CyclePacking

open Function

variable {V : Type*}

/-- `σ` packs the selected vertex set `S` in `G` with cycle lengths between `2` and `L`: every
selected vertex `v` has an arc to its successor `σ v`, and the cycle of `σ` through `v` has
length `minimalPeriod σ v` with `2 ≤ minimalPeriod σ v ≤ L`. -/
def IsCyclePacking (G : Digraph V) (L : ℕ) (S : Set V) (σ : Equiv.Perm S) : Prop :=
  ∀ v : S, G.Adj v (σ v) ∧ 2 ≤ minimalPeriod σ v ∧ minimalPeriod σ v ≤ L

/-- The vertex set `S` can be packed in `G` by cycles of lengths between `2` and `L`. -/
def IsPackable (G : Digraph V) (L : ℕ) (S : Set V) : Prop :=
  ∃ σ : Equiv.Perm S, IsCyclePacking G L S σ

variable {G : Digraph V} {L L' : ℕ} {S : Set V} {σ : Equiv.Perm S}

/-- A packing moves every selected vertex: arcs used by a packing are never self-loops. -/
theorem IsCyclePacking.apply_ne (h : IsCyclePacking G L S σ) (v : S) : σ v ≠ v := by
  intro hv
  have h1 : minimalPeriod σ v = 1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hv
  have h2 := (h v).2.1
  omega

/-- A packing for a length bound is a packing for every larger bound. -/
theorem IsCyclePacking.mono (h : IsCyclePacking G L S σ) (hL : L ≤ L') :
    IsCyclePacking G L' S σ :=
  fun v => ⟨(h v).1, (h v).2.1, (h v).2.2.trans hL⟩

/-- Packability is monotone in the length bound. -/
theorem IsPackable.mono (h : IsPackable G L S) (hL : L ≤ L') : IsPackable G L' S :=
  let ⟨σ, hσ⟩ := h
  ⟨σ, hσ.mono hL⟩

/-- The empty selection is always packable. -/
theorem isPackable_empty (G : Digraph V) (L : ℕ) : IsPackable G L ∅ :=
  ⟨1, fun v => False.elim v.property⟩

section Bridge

variable [DecidablePred (· ∈ S)]

/-- Iterating the extension of `σ` by the identity agrees with iterating `σ` on `S`. -/
theorem ofSubtype_iterate_coe (σ : Equiv.Perm S) (v : S) :
    ∀ n : ℕ, (Equiv.Perm.ofSubtype σ)^[n] (v : V) = ((σ^[n] v : S) : V)
  | 0 => rfl
  | n + 1 => by
    rw [iterate_succ_apply', iterate_succ_apply', ofSubtype_iterate_coe σ v n,
      Equiv.Perm.ofSubtype_apply_coe]

/-- Extending `σ` by the identity preserves cycle lengths on `S`. -/
theorem minimalPeriod_ofSubtype (σ : Equiv.Perm S) (v : S) :
    minimalPeriod (Equiv.Perm.ofSubtype σ) (v : V) = minimalPeriod σ v := by
  rw [minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [IsPeriodicPt, IsFixedPt, ofSubtype_iterate_coe, Subtype.coe_inj]

/-- Bridge to the one-permutation form: `S` is packable iff some permutation of all vertices
fixes every unselected vertex and, at every selected vertex, follows an arc of `G` and lies on
a cycle of length between `2` and `L`. -/
theorem isPackable_iff_exists_perm (G : Digraph V) (L : ℕ) (S : Set V) :
    IsPackable G L S ↔ ∃ τ : Equiv.Perm V, (∀ v, v ∉ S → τ v = v) ∧
      ∀ v ∈ S, G.Adj v (τ v) ∧ 2 ≤ minimalPeriod τ v ∧ minimalPeriod τ v ≤ L := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨Equiv.Perm.ofSubtype σ, fun v hv => Equiv.Perm.ofSubtype_apply_of_not_mem σ hv, ?_⟩
    intro v hv
    have hp : minimalPeriod (Equiv.Perm.ofSubtype σ) v = minimalPeriod σ ⟨v, hv⟩ :=
      minimalPeriod_ofSubtype σ ⟨v, hv⟩
    rw [Equiv.Perm.ofSubtype_apply_of_mem σ hv, hp]
    exact hσ ⟨v, hv⟩
  · rintro ⟨τ, hfix, hτ⟩
    have hmem : ∀ x, τ x ∈ S ↔ x ∈ S := by
      intro x
      constructor
      · intro hx
        by_contra hn
        rw [hfix x hn] at hx
        exact hn hx
      · intro hx
        by_contra hn
        have h2 : τ x = x := τ.injective (hfix (τ x) hn)
        rw [h2] at hn
        exact hn hx
    let σ : Equiv.Perm S := Equiv.Perm.subtypePerm (p := (· ∈ S)) τ hmem
    have hof : Equiv.Perm.ofSubtype σ = τ :=
      Equiv.Perm.ofSubtype_subtypePerm hmem
        (fun x hx => Classical.byContradiction fun hn => hx (hfix x hn))
    refine ⟨σ, fun v => ?_⟩
    have hp : minimalPeriod σ v = minimalPeriod τ v := by
      rw [← minimalPeriod_ofSubtype σ v, hof]
    rw [hp]
    exact hτ v v.2

end Bridge

section Finite

variable [Fintype V]

open Classical in
/-- The largest number of vertices that can be packed in `G` by cycles of lengths between `2`
and `L`, by exhaustive maximization over all vertex subsets. -/
noncomputable def maxCovered (G : Digraph V) (L : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset V)).filter fun S : Finset V => IsPackable G L (S : Set V)).sup
    Finset.card

/-- Every packable vertex set has at most `maxCovered G L` vertices. -/
theorem card_le_maxCovered {S : Finset V} (h : IsPackable G L (S : Set V)) :
    S.card ≤ maxCovered G L := by
  classical
  unfold maxCovered
  exact Finset.le_sup (f := Finset.card) (by simp [h])

/-- The maximum is attained by a packable vertex set. -/
theorem exists_isPackable_card_eq_maxCovered (G : Digraph V) (L : ℕ) :
    ∃ S : Finset V, IsPackable G L (S : Set V) ∧ S.card = maxCovered G L := by
  classical
  unfold maxCovered
  let F := (Finset.univ : Finset (Finset V)).filter fun T : Finset V => IsPackable G L (T : Set V)
  have hempty : (∅ : Finset V) ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [Finset.coe_empty]
    exact isPackable_empty G L⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_mem_eq_sup F ⟨∅,hempty⟩ Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hmax.symm⟩

/-- `maxCovered G L` is the greatest cardinality of a packable vertex set. -/
theorem isGreatest_maxCovered (G : Digraph V) (L : ℕ) :
    IsGreatest {n | ∃ S : Finset V, IsPackable G L (S : Set V) ∧ S.card = n}
      (maxCovered G L) :=
  ⟨exists_isPackable_card_eq_maxCovered G L, by
    rintro n ⟨S, hS, rfl⟩
    exact card_le_maxCovered hS⟩

/-- Characterization of the optimum value. -/
theorem maxCovered_eq_iff {n : ℕ} :
    maxCovered G L = n ↔ (∃ S : Finset V, IsPackable G L (S : Set V) ∧ S.card = n) ∧
      ∀ S : Finset V, IsPackable G L (S : Set V) → S.card ≤ n := by
  constructor
  · rintro rfl
    exact ⟨exists_isPackable_card_eq_maxCovered G L, fun S hS => card_le_maxCovered hS⟩
  · rintro ⟨⟨S, hS, rfl⟩, hle⟩
    obtain ⟨T, hT, hTc⟩ := exists_isPackable_card_eq_maxCovered G L
    refine le_antisymm ?_ (card_le_maxCovered hS)
    rw [← hTc]
    exact hle T hT

/-- At most every vertex can be packed. -/
theorem maxCovered_le_card (G : Digraph V) (L : ℕ) : maxCovered G L ≤ Fintype.card V := by
  classical
  unfold maxCovered
  exact Finset.sup_le fun S _ => Finset.card_le_univ S

/-- Monotonicity in the length bound. -/
theorem maxCovered_mono (G : Digraph V) : Monotone (maxCovered G) := by
  intro L L' hL
  obtain ⟨S, hS, hc⟩ := exists_isPackable_card_eq_maxCovered G L
  rw [← hc]
  exact card_le_maxCovered (hS.mono hL)

/-- With length bound at most `1` no vertex can be packed. -/
theorem maxCovered_eq_zero_of_le_one (G : Digraph V) (hL : L ≤ 1) : maxCovered G L = 0 := by
  obtain ⟨S, ⟨σ, hσ⟩, hc⟩ := exists_isPackable_card_eq_maxCovered G L
  rw [← hc, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨h2, hle⟩ := (hσ ⟨v, hv⟩).2
  omega

/-- The optimum is never `1`: a packed vertex is moved, so a packable set
with a vertex has at least two. -/
theorem maxCovered_ne_one (G : Digraph V) (L : ℕ) : maxCovered G L ≠ 1 := by
  obtain ⟨S, ⟨σ, hσ⟩, hc⟩ := exists_isPackable_card_eq_maxCovered G L
  intro h1
  rw [h1] at hc
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
  have ha : a ∈ (({a} : Finset V) : Set V) := by simp
  apply hσ.apply_ne ⟨a, ha⟩
  apply Subtype.ext
  have := (σ ⟨a, ha⟩).2
  simpa using this

end Finite

end MathlibExt.Combinatorics.CyclePacking
